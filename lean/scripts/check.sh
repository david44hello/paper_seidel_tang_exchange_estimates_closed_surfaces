#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
set -euo pipefail
cd "$(dirname "$0")/.."

if grep -rnw -E 'sorry|admit|native_decide|axiom|unsafe|implemented_by|extern' \
    LaughlinDefs.lean LaughlinGap LaughlinSurface \
    SeidelTangDefs.lean SeidelTang.lean SeidelTang RegistrySolution.lean PrintAxioms.lean; then
  echo "FAIL: forbidden token found outside RegistryChallenge.lean"
  exit 1
fi

test "$(grep -c '^  sorry$' RegistryChallenge.lean)" = 16

lake build SeidelTang RegistryChallenge RegistrySolution
output=$(lake env lean PrintAxioms.lean)
printf '%s\n' "$output"

python3 - "$output" <<'PYTHON'
import pathlib
import re
import sys

expected = re.findall(r"^#print axioms (\S+)$", pathlib.Path("PrintAxioms.lean").read_text(), re.M)
reported = {}
for name, used, empty in re.findall(
    r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|(does not depend on any axioms))",
    sys.argv[1],
):
    reported[name] = set() if empty else {item.strip() for item in used.split(",")}
allowed = {"propext", "Classical.choice", "Quot.sound"}
if set(expected) != set(reported) or any(used - allowed for used in reported.values()):
    sys.exit("Axiom output was missing an expected declaration or named an unpermitted dependency")
print(f"OK: {len(reported)}/{len(expected)} theorems verified with only standard axioms.")
PYTHON
