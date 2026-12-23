"""From Lean/, build and compare the declaration audit with the release record."""
import re
import subprocess
import sys
from pathlib import Path

lake = ["lake", *sys.argv[1:]]
subprocess.run([*lake, "build"], check=True)
result = subprocess.run([*lake, "env", "lean", "Audit.lean"], check=True,
                        stdout=subprocess.PIPE, text=True).stdout
expected = Path("AXIOM-AUDIT.txt").read_text()
if expected != result:
    raise SystemExit("Audit differs from AXIOM-AUDIT.txt")
names = []
for line in result.splitlines():
    match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line)
    if not match or set(match[2].split(", ")) - {"propext", "Quot.sound", "Classical.choice"}:
        raise SystemExit(f"Unexpected audit line: {line}")
    names.append(match[1])
if names != re.findall(r"^#print axioms (\S+)", Path("Audit.lean").read_text(), re.M) or not names:
    raise SystemExit("Missing declaration audit")
print(f"{len(names)} declarations passed the axiom audit.")
