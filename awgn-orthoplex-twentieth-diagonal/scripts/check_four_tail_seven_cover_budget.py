#!/usr/bin/env python3
"""Check integer cover budgets, not the existence of any geometric packet."""
from itertools import product
import json

rows = []
for q in range(2, 5):
    raw = 7-q
    tails = [x for x in product(range(1,5),repeat=q) if sum(x)==4]
    assert len(tails) == {2:3,3:3,4:1}[q]
    # Two histories expose a packet with at least two covers already used.
    # Only if a third history is produced does one more cover get consumed.
    # Enumerate nested natural-number inequalities from the actual callbacks.
    callbacks = sorted((q2,q3) for q2 in range(q+1) for q3 in range(q+1)
                       if q2+2 <= q and q3+1 <= q2)
    remaining = sorted({q3 for _,q3 in callbacks})
    assert remaining == {2:[],3:[0],4:[0,1]}[q]
    rows.append(dict(q=q,b=raw,a=4,h=11,residual=10-4-raw,
                     ordered_tail_sizes=tails,tertiary_callback_covers=remaining,
                     tertiary_callback_pairs=callbacks))
print(json.dumps({"scope":"arithmetic cover-role and ordered-tail census only",
                  "profiles":rows},sort_keys=True,indent=2))
