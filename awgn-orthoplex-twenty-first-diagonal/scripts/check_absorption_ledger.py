#!/usr/bin/env python3
"""Exact finite test of every nonempty guard subset, for up to 9 labels."""
import itertools
import json

checks = {"partitions": 0, "survivors": 0, "labeled_anchors": 0, "ledger_steps": 0}
for g in range(2, 10):
    labels = tuple(range(g))
    for x in labels:
        outside = [i for i in labels if i != x]
        for tags in itertools.product(range(3), repeat=len(outside)):
            # 0: other live, 1: retained guard, 2: selected guard
            live = {x} | {j for j, tag in zip(outside, tags) if tag == 0}
            guards = {j for j, tag in zip(outside, tags) if tag in (1, 2)}
            picked = {j for j, tag in zip(outside, tags) if tag == 2}
            if not picked:
                continue
            retained = guards - picked
            kept_labels = list(sorted(set(labels) - picked))
            packed = {j: i for i, j in enumerate(kept_labels)}
            reindex = {j: packed[x if j in picked else j] for j in labels}
            new_live = {reindex[j] for j in live}
            new_guards = set(range(len(kept_labels))) - new_live
            if len(new_live) != len(live) or new_guards != {reindex[j] for j in retained}:
                raise AssertionError("live count or remaining guards differ")
            if len(new_guards) + len(picked) != len(guards):
                raise AssertionError("complement cardinality failed")
            if {j for j in labels if reindex[j] == packed[x]} != {x} | picked:
                raise AssertionError("wrong anchor fiber")
            checks["partitions"] += 1
            checks["survivors"] += len(retained)
            checks["labeled_anchors"] += 1
            r, s = len(guards), len(picked)
            for p, f in ((0, 0), (0, 3), (3, 0), (3, 3)):
                d = p + r + f
                updated = (p + s, len(new_guards), d - (p + s + len(new_guards)), len(new_live))
                if updated != (p + s, r - s, f, len(live)):
                    raise AssertionError("absorption ledger step failed")
                if 2 * updated[2] + updated[1] + s != 2 * f + r:
                    raise AssertionError("potential drop failed")
                checks["ledger_steps"] += 1
print(json.dumps({"scope": "All statuses of up to 9 labels with a live anchor and a nonempty selected guard set; four dimension fixtures per partition.", **checks}, sort_keys=True))
