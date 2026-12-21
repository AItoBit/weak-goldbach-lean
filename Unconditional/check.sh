#!/usr/bin/env bash
set -euo pipefail

src="$(cd "$(dirname "$0")" && pwd)"
rev=bfc85f92f9b4bb369dd488316342444b3da4a666
builddir="${1:-$src/.proof}"
if [ ! -e "$builddir" ]; then
  git init -q "$builddir"
  git -C "$builddir" fetch --depth 1 https://github.com/elliotglazer/ternary-goldbach.git "$rev"
  git -C "$builddir" checkout --detach FETCH_HEAD
fi
cd "$builddir"
test "$(git rev-parse HEAD)" = "$rev"
git diff --exit-code HEAD --
lake env lean --version
lake exe cache get
cp "$src"/{MultisetBridge,WeakGoldbach,Audit}.lean .
lake env lean -o MultisetBridge.olean MultisetBridge.lean
printf '%s\n' 'import MultisetBridge' '#print axioms WeakGoldbach.of_ternary' |
  LEAN_PATH=. lake env lean --stdin
lake build GoldbachSolution
LEAN_PATH=. lake env lean -o WeakGoldbach.olean WeakGoldbach.lean
LEAN_PATH=. lake env lean Audit.lean | tee axioms.txt
python3 - <<'PY'
from pathlib import Path
import re
report = Path('axioms.txt').read_text()
for name in ['PalomarTernaryGoldbach.ternary_goldbach', 'WeakGoldbach.three_primes']:
    match = re.search(re.escape("'" + name + "'") + r" depends on axioms:\s*\[([^]]*)\]", report)
    if not match:
        raise SystemExit('Missing axiom report for ' + name)
    axioms = set(map(str.strip, match[1].split(',')))
    if axioms - {'propext', 'Classical.choice', 'Quot.sound'}:
        raise SystemExit('Unexpected dependencies for ' + name + ': ' + str(axioms))
    print('PASS', name, sorted(axioms))
PY
