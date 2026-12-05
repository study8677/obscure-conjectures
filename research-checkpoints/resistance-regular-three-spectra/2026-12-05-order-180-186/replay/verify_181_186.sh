#!/usr/bin/env bash
set -euo pipefail
cmp <(grep -E '^(order|survivor) 18[123] ' SCREEN_181_188.out|sort) <(grep -E '^(order|survivor) 18[123] ' COUNT_178_183.out|sort)
cmp <(grep -E '^(order|survivor) 18[456] ' SCREEN_181_188.out|sort) <(grep -E '^(order|survivor) 18[456] ' COUNT_184_188.out|sort)
python3 certify_frames.py 182_36_37_2 GRAM_182_36_37_2.in verify REPLAY_182_36_37_2.jsonl
while read -r c;do
 [[ "$c" < "187_" ]] || continue
 python3 certify_frames.py "$c" "GRAM_$c.in" verify "REPLAY_$c.jsonl"
 if grep -q '"OPEN":' "REPLAY_$c.jsonl"; then
  python3 verify_tail.py "$c" "GRAM_$c.in" "REPLAY_$c.jsonl" "TAIL_$c.jsonl"
 fi
done < START_184_188.list
