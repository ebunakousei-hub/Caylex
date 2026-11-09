"""Interleaved, identical Rust harnesses for V5/V6/review plus GAP timings."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime,timezone
import hashlib
import json
import os
from pathlib import Path
import platform
import random
import statistics
import subprocess
from gap_common import ROOT,find_gap,gap_group,gap_permutation,records,run_gap
from cases import compose,identity

HARNESS=ROOT/'benchmarks/comparison/main.rs'
DATASET=ROOT/'datasets/benchmark_groups.json'
TOOLCHAIN='+stable-x86_64-pc-windows-gnu'

def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def tree(root):
    files=[root/'Cargo.toml',root/'Cargo.lock']
    for directory in ['src','crates']:
        files+=list((root/directory).rglob('*.rs'))
    files+=list((root/'crates').rglob('Cargo.toml'))
    return {p.relative_to(root).as_posix():digest(p) for p in sorted(files)}

def build(label,root):
    work=ROOT/f'.reference/comparison-runners/{label}';work.mkdir(parents=True,exist_ok=True)
    manifest=(ROOT/'benchmarks/comparison/Cargo.toml').read_text(encoding='utf-8')
    manifest=manifest.replace('path = "../.."','path = '+json.dumps(root.as_posix()))
    manifest=manifest.replace('path = "main.rs"','path = '+json.dumps(HARNESS.as_posix()))
    (work/'Cargo.toml').write_text(manifest,encoding='utf-8')
    command=['cargo',TOOLCHAIN,'build','--release','--offline','--jobs','2','--manifest-path',str(work/'Cargo.toml')]
    result=subprocess.run(command,cwd=ROOT,capture_output=True,text=True,encoding='utf-8')
    if result.returncode:raise RuntimeError(label+'\n'+result.stdout+result.stderr)
    print('Built',label,flush=True)
    binary=work/'target/release/caylex-comparison.exe'
    return binary,dict(root=str(root),source_sha256=tree(root),runner_manifest_sha256=digest(work/'Cargo.toml'),
                       runner_lock_sha256=digest(work/'Cargo.lock'),binary_sha256=digest(binary),command=command)

def affinity():
    if os.name!='nt':return None
    import ctypes
    kernel=ctypes.WinDLL('kernel32',use_last_error=True)
    kernel.GetCurrentProcess.restype=ctypes.c_void_p
    kernel.GetProcessAffinityMask.argtypes=[ctypes.c_void_p,ctypes.POINTER(ctypes.c_size_t),ctypes.POINTER(ctypes.c_size_t)]
    kernel.SetProcessAffinityMask.argtypes=[ctypes.c_void_p,ctypes.c_size_t]
    process=kernel.GetCurrentProcess();allowed=ctypes.c_size_t();system=ctypes.c_size_t()
    if not kernel.GetProcessAffinityMask(process,ctypes.byref(allowed),ctypes.byref(system)):raise ctypes.WinError(ctypes.get_last_error())
    selected=allowed.value & -allowed.value
    if not kernel.SetProcessAffinityMask(process,selected):raise ctypes.WinError(ctypes.get_last_error())
    return selected.bit_length()-1

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--build-only',action='store_true')
    parser.add_argument('--repeats',type=int,default=9)
    parser.add_argument('--target-ms',type=int,default=30)
    parser.add_argument('--gap')
    parser.add_argument('--output',type=Path,default=ROOT/'docs/validation/performance-review-2026-11-09.json')
    args=parser.parse_args()
    if args.repeats<3 or args.target_ms<1:parser.error('at least three repeats and positive target time required')
    os.environ['CARGO_INCREMENTAL']='0'
    roots={'v5':ROOT/'.reference/before-five-steps-2026-11-09',
           'v6':ROOT/'.reference/before-v6-review-2026-11-09','review':ROOT}
    initial={label:tree(root) for label,root in roots.items()}
    with ThreadPoolExecutor(max_workers=3) as pool:
        futures={label:pool.submit(build,label,root) for label,root in roots.items()}
        builds={label:future.result() for label,future in futures.items()}
    if args.build_only:return
    cpu=affinity();rng=random.Random(20261109)
    groups=json.loads(DATASET.read_text(encoding='utf-8'))
    cases=[f'{op}:{g["name"]}' for g in groups for op in ['build','member']]
    cases+=['build:denseS6','stabilizer:A16','normalizer:blocks6','graph:edgeless10','graph:cycle20','graph:grid4','relative:regular12']
    target=args.target_ms*1_000_000;results=[]
    for case in cases:
        samples={label:[] for label in roots};iterations={}
        for label,(binary,_) in builds.items():
            probe=json.loads(subprocess.check_output([str(binary),case,'1',str(DATASET)],text=True,encoding='utf-8'))
            iterations[label]=max(1,min(1_000_000,int(target/max(1,probe['ns_per_op']))))
        for trial in range(args.repeats):
            labels=list(roots);rng.shuffle(labels)
            for label in labels:
                binary=builds[label][0]
                sample=json.loads(subprocess.check_output([str(binary),case,str(iterations[label]),str(DATASET)],text=True,encoding='utf-8'))
                sample['trial']=trial;samples[label].append(sample)
        orders={sample['order'] for values in samples.values() for sample in values}
        assert len(orders)==1,(case,orders)
        summary={label:dict(median_ns=statistics.median(s['ns_per_op'] for s in values),
                 min_ns=min(s['ns_per_op'] for s in values),max_ns=max(s['ns_per_op'] for s in values),
                 median_peak_private_commit_bytes=statistics.median(s['memory']['peak_private_commit_bytes'] for s in values),
                 median_peak_working_set_bytes=statistics.median(s['memory']['peak_working_set_bytes'] for s in values)) for label,values in samples.items()}
        results.append(dict(case=case,order=orders.pop(),summary=summary,samples=samples))
        print(case,{label:round(s['median_ns']) for label,s in summary.items()},flush=True)
    # GAP uses calibrated batches too; graph/relative/normalizer entries remain
    # Rust-only to avoid equating cached GAP attributes with fresh searches.
    script=['Print("@@META ",[GAPInfo.Version],"\\n");;', '''Bench:=function(f) local one,k,t,r,j,samples;
f();t:=NanosecondsSinceEpoch();f();one:=Maximum(1,NanosecondsSinceEpoch()-t);
k:=Minimum(1000000,Maximum(1,QuoInt(TARGET,one)));samples:=[];
for r in [1..REPEATS] do t:=NanosecondsSinceEpoch();for j in [1..k] do f();od;Add(samples,NanosecondsSinceEpoch()-t);od;
return [k,samples];end;;'''.replace('TARGET',str(target)).replace('REPEATS',str(args.repeats))]
    for case in groups:
        gens=case['generators'];query=identity(case['degree'])
        for g in gens:query=compose(query,g)
        script += [f'gens:=[{",".join(map(gap_permutation,gens))}];;',
            'Build:=function() local g;g:=Group(gens);return StabChain(g,rec(random:=1000));end;;',
            f'Print("@@TIME [\\"build:{case["name"]}\\",",Bench(Build),"]\\n");;',
            'G:=Group(gens);;S:=StabChain(G,rec(random:=1000));;SetStabChainMutable(G,StructuralCopy(S));;',
            f'q:={gap_permutation(query)};;',
            f'Print("@@TIME [\\"member:{case["name"]}\\",",Bench(function() return q in G;end),"]\\n");;']
    output=run_gap(find_gap(args.gap),'\n'.join(script),timeout=180)
    gap={name:dict(iterations=iterations,samples_total_ns=totals,median_ns=statistics.median(t/iterations for t in totals)) for name,(iterations,totals) in records(output,'@@TIME ')}
    assert len(gap)==12
    for result in results:
        result['gap']=gap.get(result['case'])
    assert all(tree(roots[label])==initial[label] for label in roots),'engine source changed during benchmark'
    for binary,meta in builds.values():assert digest(binary)==meta['binary_sha256']
    report=dict(passed=True,timestamp_utc=datetime.now(timezone.utc).isoformat(),platform=platform.platform(),processor=platform.processor(),
        rustc=subprocess.check_output(['rustc',TOOLCHAIN,'-Vv'],text=True,encoding='utf-8'),logical_cpu=cpu,
        harness_sha256=digest(HARNESS),dataset_sha256=digest(DATASET),repeats=args.repeats,target_batch_ms=args.target_ms,
        builds={label:meta for label,(_,meta) in builds.items()},gap_version=records(output,'@@META ')[0][0],results=results,
        caveats=['One machine/session; no universal speed claim.','All Rust versions use the identical harness, toolchain, profile and per-operation warmup; trials interleave versions.',
                 'Process startup, input parsing and fixture setup excluded; operation allocation and destruction included. Rust build includes input clones.',
                 'Each sample uses a fresh process; memory peaks include fixture setup, warmup and allocator high water, not just timed work.',
                 'GAP measured on the same logical CPU after Rust trials; clocks, generic dispatch, interpreted loops and GC differ.',
                 'GAP graph, relative-canonicalization and normalizer timings omitted because operation/cache semantics differ.'])
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')


if __name__=='__main__':main()
