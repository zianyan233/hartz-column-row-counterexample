#!/usr/bin/env bash
# Run from the repository root. Keep all compiled project modules temporary.
set -euo pipefail
case "${1:-}" in
    "") cd lean; exec lake env bash ../verification/replay.sh --prepared ;;
    --local) cd lean ;;
    --prepared) ;;
    *) echo 'Usage: bash verification/replay.sh [--local]' >&2; exit 2 ;;
esac
test -f HartzWitness.lean
unset PYTHONOPTIMIZE
export LEAN_NUM_THREADS=1
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work:${LEAN_PATH:-}"
lean --version | grep -F 'version 4.33.1'
for module in HartzCore HartzColumn HartzWitness; do
    lean -j1 -DwarningAsError=true -o "$work/$module.olean" "$module.lean" >"$work/$module.log" 2>&1 ||
      { cat "$work/$module.log"; exit 1; }
    cat "$work/$module.log"
done
cat "$work"/Hartz{Core,Column,Witness}.log >"$work/axioms.txt"
diff -u ../verification/axioms.txt "$work/axioms.txt"
python3 - "$work/axioms.txt" <<'PY'
import re,sys,pathlib
s=pathlib.Path(sys.argv[1]).read_text()
entries=re.findall(r"'(Hartz\.\w+)' depends on axioms: \[([^\]]+)\]",s)
assert len(entries)==len(dict(entries))==15 and 'Hartz.counterexample' in dict(entries)
for thm,v in entries:
    assert set(v.split(', ')) <= {'propext','Classical.choice','Quot.sound'},(thm,v)
for source in pathlib.Path('.').glob('Hartz*.lean'):
    assert not re.search(r'\b(sorryAx|sorry|admit|axiom|native_decide)\b',source.read_text())
print('15 standard-only axiom reports.')
PY
for cmd in verify gram; do
    python3 "../verification/$cmd.py" > "$work/$cmd.log"
    diff -u "../verification/$cmd.log" "$work/$cmd.log"
done
printf 'All three modules and both exact checks passed.\n'
