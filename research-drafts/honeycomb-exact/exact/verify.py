"""Run from anywhere. No network or third-party dependencies."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent


def run(cmd,reference=None):
    print("Running",Path(cmd[-1]).name,flush=True)
    if reference is None:
        subprocess.run(cmd,cwd=root,check=True)
        return
    raw = subprocess.check_output(cmd,cwd=root)
    if raw != (root/reference).read_bytes():
        raise ValueError("output mismatch for "+reference)
    print(raw.decode("ascii").splitlines()[-1],flush=True)


if __name__ == "__main__":
    py = [sys.executable,"-I"]
    run(py+["check_frame.py"])
    run(py+["index.py"],"ledger.txt")
    with tempfile.TemporaryDirectory() as d:
        exe = str(Path(d)/"geometry")
        run([os.environ.get("CXX","c++"),"-O3","-std=c++17","-Wall","-Wextra",
             "-pedantic","geometry.cpp","-o",exe])
        run([exe],"census.txt")
    if "--recount" in sys.argv:
        run(py+["recount.py"],"recount.txt")
    print("PASS I(A2 tensor power 4) = 1990656")
