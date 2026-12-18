"""Check the axioms in a built library and all three Solutions. Run outside the build."""
from pathlib import Path
import json
import re
import subprocess
import tempfile
import sys

root = Path(__file__).resolve().parents[1]
selection = {
    "comparator.json": 16,
    "palomar/theorem-1-6/comparator.json": 7,
    "palomar/proposition-1-14/comparator.json": 3,
}
single = len(sys.argv) > 1
if single:
    if len(sys.argv) != 2 or sys.argv[1] not in selection:
        raise SystemExit("Expected a known configuration path")
    selection = {sys.argv[1]: selection[sys.argv[1]]}
allowed = {"propext", "Classical.choice", "Quot.sound"}
solutions, selected = [], []
for path, count in selection.items():
    config = json.loads((root / path).read_bytes())
    if set(config["permitted_axioms"]) != allowed or config.get("definition_names"):
        raise SystemExit(f"Unexpected axiom or definition list in {path}")
    if len(config["theorem_names"]) != count:
        raise SystemExit(f"Unexpected selection in {path}")
    solutions.append(config["solution_module"])
    selected.extend(config["theorem_names"])
anchors = [] if single else sorted((root / "BipolarUniversality/Frozen/Anchors").glob("*.lean"))
names = ["BipolarUniversality." + p.stem for p in anchors]
targets = names + selected
if len(set(targets)) != len(targets) or (not single and (len(names), len(targets)) != (48, 74)):
    raise SystemExit("Unexpected scope")
imports = [".".join(p.relative_to(root).with_suffix("").parts) for p in anchors]
source = "".join("import " + m + "\n" for m in [*solutions, *imports])
source += "\n" + "".join("#print axioms " + n + "\n" for n in targets)

with tempfile.TemporaryDirectory(prefix="audit-", dir=root / ".lake") as tmp:
    probe = Path(tmp) / "Audit.lean"
    probe.write_text(source, encoding="utf-8")
    res = subprocess.run(["lake", "env", "lean", str(probe)], cwd=root,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                         encoding="utf-8")
print(res.stdout, end="")
res.check_returncode()
found = {}
for match in re.finditer(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", res.stdout):
    name = match[1]
    if name in found:
        raise SystemExit(f"Duplicate result for {name}")
    found[name] = {a.strip() for a in (match[2] or "").split(",") if a.strip()}
for n in targets:
    if n not in found or not found[n] <= allowed:
        raise SystemExit(f"Missing or unexpected axiom result for {n}: {found.get(n)}")
print(f"PASS {len(names)} original anchors and {len(selected)} Solution declarations")
