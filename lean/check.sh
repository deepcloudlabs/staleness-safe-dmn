#!/bin/bash
# Full check of the proofs.  Needs elan (Lean) and, on the first run, a network connection for Mathlib.
# Writes logs/build.txt, logs/kernel_replay.txt, logs/negative_test.txt and logs/result.txt and fails if any check fails.
cd "$(dirname "$0")" && mkdir -p logs || exit 1
export PATH="$HOME/.elan/bin:$PATH"
status=0

[ -d .lake/packages/mathlib ] || lake exe cache get
rm -rf .lake/build
{ lean --version; echo "Mathlib $(grep -B1 -A3 '"name": "mathlib"' lake-manifest.json | grep -i 'rev"' | tr -d ' \n' | sed 's/,$//')"; lake build 2>&1 |
  grep -v 'warning\|linter\|^$\|^  ' | grep 'Audit\|module audited\|axioms\|error\|Build completed\|sorry'; } > logs/build.txt
grep -q 'Build completed successfully' logs/build.txt || status=1

# replay every finished module in the Lean kernel, one after the other (about 24 GB of memory for the largest)
: > logs/kernel_replay.txt
for m in $(ls Staleness/*.lean | xargs -n1 basename | sed 's/.lean//'); do
  if lake env leanchecker Staleness.$m > /tmp/replay.txt 2>&1; then echo "Staleness.$m accepted" >> logs/kernel_replay.txt
  else { echo "Staleness.$m REJECTED"; cat /tmp/replay.txt; } >> logs/kernel_replay.txt; status=1; fi
done

# the audit must reject a file with a gap, an own axiom or native_decide
neg=$(mktemp -d)
cat > $neg/Negative.lean <<'L'
import Mathlib
namespace Negative
theorem gap : 1 + 1 = 3 := sorry
axiom wish : 1 + 1 = 3
theorem uses_wish : 1 + 1 = 3 := wish
theorem native : 10 ^ 3 = 1000 := by native_decide
end Negative
L
printf 'import Staleness.Audit\nimport Negative\n#audit Negative\n' > $neg/Test.lean
lake env lean -R $neg -o $neg/Negative.olean $neg/Negative.lean > /dev/null 2>&1
LEAN_PATH="$(lake env printenv LEAN_PATH):$neg" lean $neg/Test.lean 2>&1 | sed "s#$neg/##" > logs/negative_test.txt; code=${PIPESTATUS[0]}
echo "exit code $code (must not be 0)" >> logs/negative_test.txt
[ $code -ne 0 ] && grep -q 'forbidden axioms' logs/negative_test.txt || status=1
{ [ $status = 0 ] && echo "all checks passed" || echo "A CHECK FAILED"; echo "exit code $status"; } | tee logs/result.txt
exit $status
