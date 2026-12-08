#!/usr/bin/env python3
"""Stage the pinned Fourier and trivalent-network sources from OpenAI's submodule."""

import argparse
import os
from pathlib import Path
import re
import sys

project = Path(__file__).resolve().parents[1]
upstream = project / "vendor/openai-math/lean"
stage = project / ".lake/openai-source"
parser = argparse.ArgumentParser(description=__doc__)
mode = parser.add_mutually_exclusive_group()
mode.add_argument("--quantum-only", action="store_true", help="stage only the trivalent-network definitions")
mode.add_argument("--quantum-proof", action="store_true", help="stage the proof of the list-volume lower bound")
args = parser.parse_args()
fourier_roots = (
    "OAI.LinearAlgebra.FiniteFourier.CompanionStretch",
    "OAI.LinearAlgebra.FiniteFourier.CircuitReindex",
)
network_roots = ("OAI.LinearAlgebra.MatrixExponent.Diagram.Present",)
if args.quantum_proof:
    roots = network_roots + ("OAI.LinearAlgebra.MatrixExponent.BatchDescent.Hard",)
elif args.quantum_only:
    roots = network_roots
else:
    roots = fourier_roots + network_roots
imports = re.compile(r"^\s*(?:(?:public|meta)\s+)*import\s+(OAI[\w.]+)", re.M)
seen = set()
pending = list(roots)

while pending:
    module = pending.pop()
    if module in seen:
        continue
    seen.add(module)
    path = Path(*module.split(".")).with_suffix(".lean")
    src = upstream / path
    if not src.is_file():
        sys.exit(f"Missing OpenAI source {path}. Check out the required sources in the submodule.")
    pending.extend(imports.findall(src.read_text()))
    target = stage / path
    target.parent.mkdir(parents=True, exist_ok=True)
    if not target.is_symlink():
        if target.exists():
            target.unlink()
        target.symlink_to(os.path.relpath(src, target.parent))

print(f"Staged {len(seen)} OpenAI modules.")
