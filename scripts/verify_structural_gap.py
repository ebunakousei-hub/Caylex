"""Check structural group APIs, all minimal blocks and exact integer factors against GAP."""
import argparse
from datetime import datetime, timezone
import json
from pathlib import Path
import random
import subprocess
from gap_common import ROOT, find_gap, gap_group, records, run_gap, default_caylex
from validate_v5 import digest


def cases():
    out = []
    for n in range(0, 9):
        identity = list(range(n))
        cycle = [(v+1) % n for v in range(n)]
        swap = identity.copy()
        if n > 1:
            swap[0], swap[1] = swap[1], swap[0]
        reflection = [(-v) % n for v in range(n)]
        for name, gens in [('trivial', []), ('cyclic', [cycle]), ('dihedral', [cycle, reflection]), ('symmetric', [cycle, swap])]:
            out.append(dict(name=f'{name}-{n}', degree=n, generators=gens, other_generators=[swap]))
    for n in [12, 18, 24]:
        out.append(dict(name=f'cyclic-{n}', degree=n, generators=[[(v+1) % n for v in range(n)]], other_generators=[]))
    rng = random.Random(20261109)
    for i in range(32):
        n = 6
        gens = []
        for _ in range(rng.randrange(1, 4)):
            p = list(range(n)); rng.shuffle(p); gens.append(p)
        p = list(range(n)); rng.shuffle(p)
        out.append(dict(name=f'random-{i}', degree=n, generators=gens, other_generators=[p]))
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--gap')
    parser.add_argument('--caylex', type=Path, default=default_caylex())
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    dataset = ROOT/'datasets/structural_audit.json'
    inputs = cases()
    assert json.loads(dataset.read_text()) == inputs, 'structural fixture changed'
    binary = ROOT/'target/release/examples/audit_structural.exe'
    actual = json.loads(subprocess.check_output([str(binary), str(dataset)], encoding='utf-8'))
    assert len(actual['groups']) == len(inputs)
    script = ['Print("@@META ",[GAPInfo.Version],"\\n");;']
    for i, (case, answer) in enumerate(zip(inputs, actual['groups'])):
        n = case['degree']
        script += [f'G:={gap_group(case["generators"])};;H:={gap_group(case["other_generators"])};;D:=[1..{n}];;',
                   'J:=Group(Concatenation(GeneratorsOfGroup(G),GeneratorsOfGroup(H),[()]));;',
                   'contained:=IsSubgroup(G,H);;normal:=contained and IsNormal(G,H);;idx:=fail;;if contained then idx:=String(Index(G,H));fi;',
                   'trans:=Length(D)>0 and IsTransitive(G,D);;prim:=trans and (Length(D)=1 or IsPrimitive(G,D));;k:=0;;if trans then k:=Transitivity(G,D);fi;',
                   'bs:=[];;if Length(D)>2 and trans and not prim then bs:=RepresentativesMinimalBlocks(G,D);fi;',
                   'ds:=[G];;while Size(Last(ds))>1 do next:=DerivedSubgroup(Last(ds));if next=Last(ds) then break;fi;Add(ds,next);od;',
                   'ls:=[G];;while Size(Last(ls))>1 do next:=CommutatorSubgroup(G,Last(ls));if next=Last(ls) then break;fi;Add(ls,next);od;']
        blocks = [[v+1 for v, label in enumerate(labels) if label == 0] for labels in answer['minimal_blocks']]
        flags = [f'Size(G)={answer["order"]}', f'IsTrivial(G)={str(answer["trivial"]).lower()}',
                 f'IsAbelian(G)={str(answer["abelian"]).lower()}', f'IsSolvableGroup(G)={str(answer["solvable"]).lower()}',
                 f'IsNilpotentGroup(G)={str(answer["nilpotent"]).lower()}',
                 f'ForAll(GeneratorsOfGroup(G),p->SignPerm(p)=1)={str(answer["even"]).lower()}',
                 f'trans={str(answer["transitive"]).lower()}', f'prim={str(answer["primitive"]).lower()}',
                 f'k={answer["transitivity"]}', f'Set(bs)=Set({json.dumps(blocks)})',
                 f'contained={str(answer["subgroup"]).lower()}', f'normal={str(answer["normal"]).lower()}',
                 'idx='+('fail' if answer['index'] is None else json.dumps(answer['index'])),
                 f'DerivedSubgroup(G)={gap_group(answer["derived"])}',
                 f'NormalClosure(J,H)={gap_group(answer["normal_closure"])}',
                 f'CommutatorSubgroup(G,H)={gap_group(answer["commutator"])}',
                 'ds=['+','.join(gap_group(g) for g in answer['derived_series'])+']',
                 'ls=['+','.join(gap_group(g) for g in answer['lower_central_series'])+']']
        script += [f'Print("@@STRUCT [{i},",[{",".join(flags)}],"]\\n");;']
    script += [f'Print("@@FACT ",Collected(FactorsInt({actual["integer"]})),"\\n");;']
    result = run_gap(find_gap(args.gap), '\n'.join(script), timeout=180)
    checks = records(result, '@@STRUCT ')
    assert len(checks) == len(inputs)
    for i, flags in checks:
        assert all(flags), (inputs[i]['name'], [j for j,v in enumerate(flags) if not v])
    expected = [[str(p), e] for p,e in records(result, '@@FACT ')[0]]
    assert expected == actual['factors']
    report = dict(passed=True, timestamp_utc=datetime.now(timezone.utc).isoformat(),
                  gap_version=records(result, '@@META ')[0][0], group_cases=len(inputs),
                  property_and_group_equalities=sum(len(flags) for _,flags in checks), exact_factorization=actual['factors'],
                  dataset_sha256=digest(dataset), example_executable_sha256=digest(binary),
                  engine_executable_sha256=digest(args.caylex))
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2)+'\n', encoding='utf-8')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
