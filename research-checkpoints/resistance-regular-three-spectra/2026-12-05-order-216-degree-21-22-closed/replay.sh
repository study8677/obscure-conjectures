#!/usr/bin/env bash
set -euxo pipefail
cd "$(dirname "$0")"
p="$PWD"; t=$(mktemp -d);trap 'rm -rf "$t"' EXIT
python3 scripts/line.py | cmp certificates/LINE.txt -
g++ -O3 -std=c++17 scripts/enum.cpp -o "$t/enum"
cd "$t"
for k in 0 2 4 6;do
  m=$((22-k)); e=$((164-27*k/2))
  python3 "$p/scripts/directions.py" "$m" "$e" > "$k.in"
  ./enum "$m" <"$k.in" >"$k.masks" 2>"$k.counts"
  if [ "$k" -eq 0 ] || [ "$k" -eq 2 ]; then test ! -s "$k.counts"; else cmp "$p/certificates/$k.counts" "$k.counts"; fi
  case "$k" in 0|2) test ! -s "$k.masks";;
   *)
    g++ -O3 -std=c++17 "$p/scripts/$k.cpp" -o "$k.check"
    python3 "$p/scripts/input.py" "$k" "$m" | "./$k.check" >"$k.out"
    test "$(wc -l <"$k.out")" -eq "$(wc -l <"$k.masks")"
    awk 'NF!=8||$8!=0{bad=1}END{exit bad}' "$k.out"
    ;;
  esac
done
sha256sum -c "$p/certificates/LOCAL-RESULTS.sha256"
echo "Order 216 degree 21/22 spectrum excluded."
