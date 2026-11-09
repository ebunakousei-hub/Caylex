"""Run isolated wall-time and OS memory enforcement probes on the final binary."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time
from gap_common import default_caylex


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--caylex', type=Path, default=default_caylex())
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    started = time.monotonic_ns()
    wall = subprocess.run([str(args.caylex), '--time-limit-ms', '50', 'graph6', '-'],
                          input='{"degree":100000,"edges":[]}', text=True, encoding='utf-8', capture_output=True, timeout=10)
    elapsed = time.monotonic_ns() - started
    assert wall.returncode and not wall.stdout and 'time limit' in wall.stderr
    assert elapsed < 5_000_000_000
    memory = None
    if os.name == 'nt':
        probe = subprocess.run([str(args.caylex), 'group', '-'],
            input=json.dumps(dict(degree=4, generators=[[1,2,3,0]],time_limit_ms=5000,memory_limit_bytes=67108864)),
            text=True,encoding='utf-8',capture_output=True,check=True,timeout=10)
        memory = json.loads(probe.stdout)['resources']
        assert memory['memory_metric']=='private_commit' and memory['supervised']
        assert memory['process_memory_bytes']<67108864
        allocation = subprocess.run([str(args.caylex), '--memory-limit-bytes', '67108864', 'graph6', '-'],
            input='{"degree":100000000,"edges":[]}',text=True,encoding='utf-8',capture_output=True,timeout=10)
        assert allocation.returncode and not allocation.stdout and 'memory allocation' in allocation.stderr
    report = dict(passed=True,timestamp_utc=datetime.now(timezone.utc).isoformat(),
                  wall_limit_ms=50, observed_command_wall_ns=elapsed,
                  memory_limit_bytes=67108864 if memory else None, process_counters=memory,
                  allocation_request_bytes=400000000 if memory else None,
                  os_memory_test_skipped=memory is None,
                  engine_executable_sha256=hashlib.sha256(args.caylex.read_bytes()).hexdigest())
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(report,indent=2))


if __name__ == '__main__': main()
