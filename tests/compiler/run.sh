#!/bin/bash
# The compiler's own behaviour: the command lines of cli.txt, every program of neg/, which must be
# refused, every program of prover/, compiled in four modes and run (a check the prover erased
# wrongly shows as a missing bounds panic, or under --keep-checks as a panic of its own), and every
# program of lang/, compiled and run, where leanc must do what official Lean does. For each case
# the exit status, standard output and error, and whether an output and a map were written and with
# which mode, must be what expected.txt says. Never a size or a byte: those are
# the rest of the suite's business. In lines that begin "leanc: " (statistics, counts) numbers are
# compared as N, since they count the runtime too.
#
#   tests/compiler/run.sh            compare with expected.txt (needs build/leanc)
#   tests/compiler/run.sh --regen    write expected.txt from what the compiler does
#   LEANC=FILE tests/compiler/run.sh   the same with another compiler
set -u
export LC_ALL=C   # the order of neg/*.lean, and of expected.txt
REGEN=${1:-}
cd "$(dirname "$0")/../.."
umask 022   # the modes in expected.txt are those of this umask
REPO=$PWD D=tests/compiler
LEANC=$(realpath "${LEANC:-build/leanc}")
W=$REPO/build/tests/compiler
printf -v qout %q "$W/out"; printf -v qmap %q "$W/map"; printf -v qrepo %q "$REPO"   # quoted for eval
rm -rf "$W"; mkdir -p "$W"
# The negative programs run plain; three also with -v --whole, which pins where the prover's line falls
# against a later pass's error.
WHOLE="cap_function_too_large gen_vector_operand_out_of_range cap_update_too_many_fields"
{ grep -v '^ *#' $D/cli.txt | grep -v '^ *$'
  for f in $D/neg/*.lean; do
    n=$(basename "$f" .lean)
    echo "neg/$n  -I rt -I lib -o @OUT @D/neg/$n.lean"
    case " $WHOLE " in *" $n "*) echo "neg/$n.whole  -v --whole -I rt -I lib -o @OUT @D/neg/$n.lean" ;; esac
  done
  for f in $D/prover/*.lean; do
    n=$(basename "$f" .lean)
    for m in "" .whole .keep .whole.keep; do
      o=${m//.whole/ --whole}; o=${o//.keep/ --keep-checks}
      echo "prover/$n$m  @run$o -I rt -o @OUT @D/prover/$n.lean"
    done
  done
  for f in $D/lang/*.lean; do
    n=$(basename "$f" .lean)
    echo "lang/$n  @run -I rt -o @OUT @D/lang/$n.lean"
  done; } > "$W/cases"

lit() { awk -v a="$1" -v b="$2" '{ while ((i = index($0, a)) > 0) $0 = substr($0, 1, i - 1) b substr($0, i + length(a)); print }'; }
norm() { lit "$W/out" @OUT | lit "$W/map" @MAP | lit "$REPO" @REPO | awk -v p="$1" '/^leanc: / { gsub(/[0-9]+/, "N") } { print p $0 }'; }

while read -r name args; do
  out=$W/out map=$W/map cwd=$REPO mask= pid= run=
  rm -rf "$out" "$map" "$W/cwd"
  args=${args//@OUT/"$qout"}; args=${args//@MAP/"$qmap"}; args=${args//@REPO/"$qrepo"}; args=${args//@D/$D}
  eval "set -- $args"
  while [ $# -gt 0 ]; do
    case $1 in
      @pre=ro444) echo old > "$out"; chmod 444 "$out" ;;
      @pre=rw600) echo old > "$out"; chmod 600 "$out" ;;
      @pre=running) cp /bin/sleep "$out"; "$out" 60 & pid=$!
        for _ in 1 2 3 4 5 6 7 8 9 10; do [ "$(readlink /proc/$pid/exe)" = "$out" ] && break; sleep 0.05; done ;;
      @cwd) cwd=$W/cwd; mkdir -p "$cwd" ;;
      @umask=*) mask=${1#@umask=} ;;
      @run) run=1 ;;
      *) break ;;
    esac
    shift
  done
  (cd "$cwd" && { [ -z "$mask" ] || umask "$mask"; } && exec timeout 120 "$LEANC" "$@") \
    > "$W/stdout" 2> "$W/stderr" < /dev/null
  code=$?
  [ -z "$pid" ] || { kill "$pid"; wait "$pid"; } 2> /dev/null
  [ "$cwd" = "$REPO" ] || [ ! -e "$cwd/a.out" ] || mv "$cwd/a.out" "$out"
  files=
  [ ! -e "$out" ] || files="$files  output $(stat -c %a "$out")"
  [ ! -e "$map" ] || files="$files  map $(stat -c %a "$map")"
  echo "== $name  exit $code$files"
  norm '> ' < "$W/stdout"
  norm '| ' < "$W/stderr"
  if [ -n "$run" ] && [ -e "$out" ]; then
    timeout 60 "$out" > "$W/stdout" 2> "$W/stderr" < /dev/null
    echo "-- run  exit $?"
    norm '> ' < "$W/stdout"
    norm '| ' < "$W/stderr"
  fi
done < "$W/cases" > "$W/actual.txt"

n=$(wc -l < "$W/cases")
if [ "$REGEN" = --regen ]; then
  cp "$W/actual.txt" $D/expected.txt; echo "tests/compiler: $n cases written to $D/expected.txt"
elif diff -u $D/expected.txt "$W/actual.txt"; then
  echo "tests/compiler: $n cases, all as expected"
else
  echo "tests/compiler: FAIL (above: - expected, + this compiler)"; exit 1
fi
