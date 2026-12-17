#!/usr/bin/env python3
"""Check the arXiv v1 source, manifest citations and paper-to-Lean result index."""
import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "source"
VERSION = "2612.18916v1"
PDF_SHA256 = "dd00286a28c9c8f456681b922b98a7bb90accee2d6620c561db5c46bd646487f"


def require(ok: bool, message: str) -> None:
    if not ok:
        raise SystemExit(message)


def main() -> None:
    pins = {}
    for line in (SOURCE / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        pins[name] = digest
    require(pins.get("universality.pdf") == PDF_SHA256, f"Expected https://arxiv.org/pdf/{VERSION}")
    for name, digest in pins.items():
        require(hashlib.sha256((SOURCE / name).read_bytes()).hexdigest() == digest,
                f"SHA256 mismatch for source/{name}")

    # A page break in the transcript is a form feed, not another line.
    lines = (SOURCE / "paper.txt").read_text(encoding="utf-8").split("\n")
    require(any(f"arXiv:{VERSION}" in line for line in lines[:10]), "Wrong paper version")
    revision = "paper.txt sha256:" + pins["paper.txt"]
    manifest = (ROOT / "frozen-anchor-manifest.json").read_bytes()
    anchors = json.loads(manifest)["anchors"]
    results = (ROOT / "RESULTS.md").read_text(encoding="utf-8")
    theorems = 0
    for entry in anchors:
        source = entry["source"]
        name = entry["export"]
        require(source["revision"] == revision, f"Stale transcript hash for {name}")
        match = re.fullmatch(r"paper\.txt:L(\d+)-L?(\d+)", source["range"])
        if not match:
            raise SystemExit(f"Invalid source range for {name}")
        start, end = map(int, match.groups())
        require(1 <= start <= end <= len(lines) and any(t.strip() for t in lines[start - 1:end]),
                f"Empty or out-of-bounds source range for {name}")
        if entry["kind"] == "theorem":
            theorems += 1
            link = (f"[`{name}`]({entry['path']}) | "
                    f"[L{start}-{end}](source/paper.txt#L{start}-L{end})")
            require(results.count(link) == 1, f"Missing or stale RESULTS.md row for {name}")
    require(results.count("](BipolarUniversality/Frozen/Anchors/") == theorems,
            "Unexpected theorem rows in RESULTS.md")

    for file in ["graph/DEPGRAPH.header.md", "DEPGRAPH.md", "DEPGRAPH_COVERAGE.md"]:
        graph = (ROOT / file).read_text(encoding="utf-8")
        require(f"CORPUS: source/{revision} (arXiv:{VERSION})" in graph, f"Stale source in {file}")
        if file != "DEPGRAPH_COVERAGE.md":
            digest = hashlib.sha256(manifest).hexdigest()
            require(f"FROZEN_MANIFEST: frozen-anchor-manifest.json | sha256:{digest}" in graph,
                    f"Stale manifest in {file}")
    print(f"arXiv:{VERSION} OK ({len(anchors)} citations, {theorems} theorem links)")


if __name__ == "__main__":
    main()
