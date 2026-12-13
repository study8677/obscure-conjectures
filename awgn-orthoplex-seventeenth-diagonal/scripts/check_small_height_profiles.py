#!/usr/bin/env python3
"""Replay the low-height integer profile cuts, not their geometric proofs."""
from itertools import product
import json
from pathlib import Path
import sys

# These exclusions are explicit propositions delivered by the Lean reductions.
removed_b = {
    (7,2): {0,1,2,3}, (7,3): {0,1},
    (8,2): {0,1,2,3,4}, (8,3): {0,1,2}, (8,4): {0},
    (9,2): {0,1,2,3,4,5}, (9,3): {0,1,2,3}, (9,4): {0,1},
}

def fixture():
    inferred = sorted((h,a,b,q) for h,a,b,q in product((7,8,9),range(10),range(10),range(2,10))
                      if a+b+q == h and q <= a and a+b < 8)
    for h,a,b,q in inferred:
        assert b in removed_b[h,q]
    assert set((h,q,b) for h,_,b,q in inferred)=={(h,q,b) for (h,q),bs in removed_b.items() for b in bs}
    return {"scope":"finite arithmetic only; excludes no geometric configuration on its own",
            "profiles_before_cuts":[list(i) for i in inferred], "profiles_after_cuts":[]}

mode, arg = sys.argv[1:]
path=Path(arg)
expected=fixture()
if mode=="--write":
    path.write_text(json.dumps(expected,indent=2)+"\n")
elif mode!="--verify" or json.loads(path.read_text())!=expected:
    raise SystemExit("certificate mismatch")
print(f"PASS: all {len(expected['profiles_before_cuts'])} small-height integer profiles removed by the recorded cuts")
