#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
p=2026-12-05-order-192-
python3 scripts/check_spectra.py ..
while read -r d e a b c m label command;do
 test -f "../$p$label/$command"
done < spectra-map.tsv
bash "../${p}rank5-complete-index/replay.sh" --check-index
if [[ ${1:-} == --check-index ]];then exit 0;fi
test "$#" -eq 0
bash "../${p}first/replay.sh"
while read -r label entry;do
 case "$entry" in
 *.sh) bash "../$p$label/$entry";;
 *.py) (cd "../$p$label";python3 "$entry");;
 *) exit 2;;
 esac
done < <(awk '{print $7,$8}' spectra-map.tsv | LC_ALL=C sort -u)
