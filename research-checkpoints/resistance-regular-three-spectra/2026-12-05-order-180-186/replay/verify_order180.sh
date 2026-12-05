#!/usr/bin/env bash
set -euo pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
cmp <(grep '^survivor 180 ' SCREEN_161_180.out | sort) <(grep '^survivor 180 ' COUNT_178_183.out | sort)
while read -r c; do
 python3 certify_frames.py "$c" "GRAM_$c.in" verify "REPLAY_$c.jsonl"
 if test -e "TAIL_$c.jsonl"; then python3 verify_tail.py "$c" "GRAM_$c.in" "REPLAY_$c.jsonl" "TAIL_$c.jsonl"; else ! grep -q OPEN "REPLAY_$c.jsonl" || exit 1; fi
done < START_180.list
for c in 180_23_25_4 180_24_25_4 180_26_28_4 180_27_28_4 180_30_31_4; do
 case "$c" in
 180_23*) args=(4 90 90 8 12 450 1);;
 180_24*) args=(4 176 4 9 12 408 1);;
 180_26*) args=(4 106 74 14 16 667 13);;
 180_27*) args=(4 36 144 8 26 1008 1);;
 180_30*) args=(4 28 152 38 63 2660 1);;
 esac
 ./.replay-build/verifycapfast "${args[@]}" "GRAM_$c.in" "CAP_$c.out" | cmp - "RED_$c.in"
 summary="FIN_$c.jsonl"
 test "$c" != 180_30_31_4 || summary=MERGED_180_30_31_4.jsonl
 python3 certify_frames.py "$c" "RED_$c.in" verify "$summary"
 if grep -q '"OPEN":' "$summary"; then
   python3 verify_tail.py "$c" "RED_$c.in" "$summary" "GT_$c.jsonl"
 fi
done
