#!/bin/bash
# Recompile each V62 Lean file, one at a time, and report forbidden tokens and axioms.
# Set LEAN_PROJECT to a Lake project pinned to the lean-toolchain and lake-manifest.json in this folder,
# with this folder's V* directories copied under $LEAN_PROJECT/Sortproofs/. elan (lake) must be on PATH.
cd "${LEAN_PROJECT:?set LEAN_PROJECT to your Lake project}"
ls Sortproofs/V63B/
for f in Sortproofs/V63B/*.lean; do
  echo "===== $f"
  grep -nE '\bsorry\b|\badmit\b|^\s*axiom\b|native_decide|implemented_by|\bunsafe\b' "$f" && echo "FORBIDDEN TOKEN FOUND" || echo "no forbidden tokens"
  out=$(lake env lean "$f" 2>&1)
  echo "exit=$?"
  echo "$out" | grep -E 'error' | head -5
  echo "$out" | grep -E 'depends on axioms|does not depend' | sed 's/^/  /'
  echo "$out" | grep -E 'axioms' | grep -vE 'propext|Classical.choice|Quot.sound|does not depend' && echo "UNEXPECTED AXIOM LINE"
done
echo RECHECK_DONE
