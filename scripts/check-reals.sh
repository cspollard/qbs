#!/bin/sh
# Strict check of reals/, the modules that use agda-reals (library reals/qbs-reals.agda-lib): every module must
# typecheck with no output, and there are no postulates or holes.  Run by `make check-reals`.
# Agda takes the library file from the working directory, so the checks run inside reals/.
cd "$(dirname "$0")/.." || exit 1
if [ ! -f lib/agda-reals/agda-reals.agda-lib ]; then
  echo "run: git submodule update --init lib/agda-reals" >&2
  exit 1
fi
cd reals || exit 1
fails=0
count=0
for f in $(find QBS -name '*.agda' | sort); do
  echo "agda reals/$f"
  count=$((count + 1))
  out=$("${AGDA:-agda}" "$f" 2>&1)
  status=$?
  out=$(printf '%s\n' "$out" | grep -v Checking)
  if [ "$status" -ne 0 ] || [ -n "$out" ]; then
    echo "== reals/$f"
    printf '%s\n' "$out" | head -8
    fails=$((fails + 1))
  fi
done
if grep -rnE 'postulate|\{!' QBS --include='*.agda'; then
  echo "postulate or hole found"
  fails=$((fails + 1))
fi
echo "files: $count, failures: $fails"
[ "$fails" -eq 0 ]
