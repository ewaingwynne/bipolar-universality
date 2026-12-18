"""Check the axioms in a built library and its Solution. Run outside the build."""
from pathlib import Path
import json
import re
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
config = json.loads((root / "comparator.json").read_bytes())
allowed = {"propext", "Classical.choice", "Quot.sound"}
if set(config["permitted_axioms"]) != allowed or config.get("definition_names"):
    raise SystemExit("Unexpected axiom list")
anchors = sorted((root / "BipolarUniversality/Frozen/Anchors").glob("*.lean"))
names = ["BipolarUniversality." + p.stem for p in anchors]
targets = names + config["theorem_names"]
if len(names) != 48 or len(targets) != 74 or len(set(targets)) != 74:
    raise SystemExit("Unexpected scope")
imports = [".".join(p.relative_to(root).with_suffix("").parts) for p in anchors]
source = "".join("import " + m + "\n" for m in [config["solution_module"], *imports])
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
print("PASS 48 original theorems and 26 Solution declarations")
