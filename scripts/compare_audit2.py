"""Compare the saved pre-audit source with the current engine on shared inputs."""
import argparse
import csv
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import platform

from gap_common import ROOT


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def source_digest(root):
    files = [root / "Cargo.toml", root / "Cargo.lock"]
    files += list((root / "src").rglob("*.rs"))
    files += list((root / "crates").rglob("*.rs"))
    files += list((root / "crates").rglob("Cargo.toml"))
    digest = hashlib.sha256()
    for path in sorted(files):
        digest.update(path.relative_to(root).as_posix().encode() + b"\0")
        digest.update(path.read_bytes() + b"\0")
    return digest.hexdigest()


def rows(path):
    result = {}
    for row in csv.DictReader(path.read_text(encoding="utf-8-sig").splitlines()):
        name = row.pop("case")
        if name in result:
            raise ValueError(f"duplicate case: {path}: {name}")
        for key in list(row):
            if key == "samples_ns":
                row[key] = [int(x) for x in row[key].split("|")]
            elif key not in {"order", "kind", "status"}:
                row[key] = int(row[key])
        if row.get("status") == "node_limit":
            # The common harness cannot inspect partial failed search state.
            row.update(order=None, leaves=None, refinement_calls=None)
        result[name] = row
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--directory", type=Path, default=ROOT / "docs/validation")
    parser.add_argument("--snapshot", type=Path, default=ROOT / ".reference/before-audit2")
    parser.add_argument("--date", default="2026-11-08")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    results, harnesses, inputs = [], {}, {}
    for bench in ["engine", "workloads", "audit2"]:
        path = Path("benches") / f"{bench}.rs"
        current_hash, old_hash = sha256(ROOT / path), sha256(args.snapshot / path)
        if current_hash != old_hash:
            raise ValueError(f"before/after harness differs: {path}")
        harnesses[str(path)] = current_hash
        pair = []
        for phase in ["before", "after"]:
            csv_path = args.directory / f"{bench}-audit2-{phase}-{args.date}.csv"
            inputs[csv_path.name] = sha256(csv_path)
            pair.append(rows(csv_path))
        before, after = pair
        if before.keys() != after.keys():
            raise ValueError(f"case sets differ: {bench}")
        for name, old in before.items():
            new = after[name]
            complete = old.get("status", "ok") == new.get("status", "ok") == "ok"
            if complete and old["order"] != new["order"]:
                raise ValueError(f"order/degree mismatch: {name}")
            item = dict(case=name, harness=bench, before=old, after=new)
            if complete:
                fields = ["build_median_ns", "membership_median_ns"] if bench == "engine" else ["median_ns"]
                item["before_over_after"] = {key: old[key] / new[key] for key in fields}
            results.append(item)
    # Calculated array payload for precisely the 64-vertex/1024-color fixture.
    # Vec headers, allocator capacity, transient sorting and RSS are excluded.
    n, m, colors, usize_bytes, u32_bytes = 64, 1024, 1024, 8, 4
    old_offsets = 2 * colors * (n + 1) * usize_bytes
    new_offsets = 2 * (n + 1) * usize_bytes
    report = dict(
        timestamp_utc=datetime.now(timezone.utc).isoformat(),
        platform=platform.platform(),
        toolchain="rustc 1.99.1 x86_64-pc-windows-gnu; release; thin LTO; codegen-units=1",
        repeats=7,
        method="Prebuilt before/after executables run sequentially, per harness, with identical source and inputs. No concurrent builds or GAP runs. Untimed warmups; seven-sample medians.",
        source_sha256=dict(before=source_digest(args.snapshot), after=source_digest(ROOT)),
        reference_audit_sha256=sha256(args.snapshot / "audit-report.md"),
        shared_harness_sha256=harnesses,
        csv_sha256=inputs,
        caveats=[
            "Short elapsed timings vary with CPU scheduling, allocator and cache state; these are not confidence intervals or universal speed guarantees.",
            "Node-limit timings measure incomplete searches. No speed ratio is computed against a completed result; missing partial counters are null.",
            "storage_bytes_lower_bound is the library's main retained array payload, not allocator/Arc/HashMap overhead or process RSS.",
            "peak_transversal_cache_bytes covers construction-time transversal array payload only, not total peak memory.",
            "Group preparation is included in search timings. Colored graph construction and analysis are timed separately.",
            "The colors1024-build order column in the shared harness denotes degree, not a computed group order.",
        ],
        colored_csr_calculated_payload=dict(
            degree=n, edges=m, edge_colors=colors,
            before_offset_bytes=old_offsets, after_offset_bytes=new_offsets,
            before_total_bytes=old_offsets + 2 * m * u32_bytes + n * u32_bytes,
            after_total_bytes=new_offsets + 4 * m * u32_bytes + n * u32_bytes,
            measured_rss=False,
        ),
        results=results,
    )
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"Compared {len(results)} cases; report: {args.output}")


if __name__ == "__main__":
    main()
