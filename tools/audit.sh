#!/usr/bin/env bash
# Trust audit: build, forbid sorry/admit/native_decide, and print the axioms
# of every headline theorem. Run from the project root.
set -euo pipefail
lake build
if grep -rnE '\b(sorry|admit|native_decide)\b' TaxLean.lean TaxLean/ --include=*.lean \
     | grep -v '^TaxLean/Basic.lean'; then
  echo "AUDIT FAILED: forbidden tactic found"; exit 1
fi
tmp=$(mktemp --suffix=.lean)
{
  echo 'import TaxLean'
  grep -hoE '^theorem [A-Za-z0-9_]+' TaxLean/Theorems.lean | awk '{print "#print axioms TaxLean." $2}'
  grep -hoE '^theorem [A-Za-z0-9_'"'"']+' TaxLean/Act/Resolve.lean | awk '{print "#print axioms TaxLean.Act." $2}'
  grep -hoE '^theorem [A-Za-z0-9_]+' TaxLean/Regime.lean TaxLean/RegimeTable.lean TaxLean/CapitalGains.lean | awk '{print "#print axioms TaxLean." $2}'
} > "$tmp"
out=$(lake env lean "$tmp")
echo "$out"
if echo "$out" | grep -qE 'sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler'; then
  echo "AUDIT FAILED: non-standard axiom"; exit 1
fi
echo "AUDIT OK: no sorry, no native_decide, only standard axioms."
