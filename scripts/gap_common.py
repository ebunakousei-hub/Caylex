"""GAP subprocess support. No optional Python packages are required."""
import json
import os
from pathlib import Path
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[1]


def find_gap(explicit=None):
    candidate = explicit or os.environ.get("GAP_BIN") or shutil.which("gap")
    if not candidate and os.name == "nt":
        installs = sorted(Path("C:/Program Files").glob("GAP-*/runtime/opt/gap-*/gap.exe"))
        if installs:
            candidate = str(installs[-1])
    if not candidate:
        raise RuntimeError("GAP not found; supply --gap or set GAP_BIN")
    return str(candidate)


def gap_environment(executable):
    env = dict(os.environ)
    # The Windows GAP distribution needs its Cygwin DLLs. Do not launch gap.bat:
    # it opens an interactive terminal rather than the machine-readable process.
    path = Path(executable).resolve()
    if os.name == "nt" and path.parent.parent.parent.name == "runtime":
        runtime_bin = path.parent.parent.parent / "bin"
        env["PATH"] = str(runtime_bin) + os.pathsep + env.get("PATH", "")
    return env


def run_gap(executable, script, timeout=180):
    prologue = 'SizeScreen([1000000,1000000]);;\nReset(GlobalMersenneTwister,20261108);;\nReset(GlobalRandomSource,20261108);;\n'
    result = subprocess.run([executable, "-q", "-b", "-T"],
                            input=prologue + script + "\nQUIT;\n",
                            text=True, capture_output=True, timeout=timeout,
                            env=gap_environment(executable))
    if result.returncode or "Error," in result.stdout or "Error," in result.stderr:
        raise RuntimeError(f"GAP failed ({result.returncode}):\n{result.stdout[-2000:]}\n{result.stderr[-4000:]}")
    return result.stdout


def gap_permutation(images):
    return "PermList(" + json.dumps([x + 1 for x in images]) + ")"


def gap_group(generators):
    return "Group([" + ",".join(gap_permutation(p) for p in generators) + "])" if generators else "Group(())"


def caylex(executable, command, requests):
    result = subprocess.run([str(executable), command, "-"], input=json.dumps(requests),
                            capture_output=True, text=True, timeout=180)
    if result.returncode:
        raise RuntimeError(f"Caylex failed: {result.stderr}")
    return json.loads(result.stdout)


def default_caylex():
    return ROOT / "target" / "release" / ("caylex.exe" if os.name == "nt" else "caylex")


def records(output, prefix):
    return [json.loads(line[len(prefix):]) for line in output.splitlines() if line.startswith(prefix)]
