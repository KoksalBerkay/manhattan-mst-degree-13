#!/bin/sh
set -eu
cd "$(dirname "$0")"
if [ "$#" -eq 0 ]; then
  exec lake env sh ./check.sh --direct lean ""
fi
if [ "$#" -ne 3 ] || [ "$1" != "--direct" ]; then
  printf '%s\n' 'Usage: sh check.sh [--direct /path/to/lean /colon-separated/dependency-paths]' >&2
  exit 2
fi
compiler=$2
deps=$3
# lake env supplies the dependency path to the child after evaluating arguments.
if [ -z "$deps" ] && [ -n "${LEAN_PATH:-}" ]; then deps=$LEAN_PATH; fi
out="$PWD/.lean-check"
mkdir -p "$out"
export LEAN_PATH="$out${deps:+:$deps}"
log="$out/axioms.txt"
: >"$log"
for unit in Metric Octahedron Perturb TreeBridge MST Witness; do
  printf '%s\n' "Lean: $unit"
  if "$compiler" -j 1 -DwarningAsError=true -o "$out/$unit.olean" "$unit.lean" >"$out/$unit.log" 2>&1; then
    tee -a "$log" <"$out/$unit.log"
  else
    cat "$out/$unit.log" >&2
    exit 1
  fi
done
if grep -Eq '(^|[^[:alnum:]_])(sorryAx|ofReduceBool|native_decide)([^[:alnum:]_]|$)' "$log"; then
  printf '%s\n' 'Unexpected proof dependence in audit.' >&2
  exit 1
fi
unexpected=$(sed -n 's/^.* depends on axioms: //p' "$log" |
  grep -Fvx '[propext, Classical.choice, Quot.sound]' || true)
if [ -n "$unexpected" ]; then
  printf '%s\n' "Unexpected axiom set: $unexpected" >&2
  exit 1
fi
if ! grep -F 'ManhattanMST.manhattan_mst_exact' "$log" >/dev/null; then
  printf '%s\n' 'Missing final axiom audit.' >&2
  exit 1
fi
printf '%s\n' 'All six Lean modules and final axiom audit passed.'
