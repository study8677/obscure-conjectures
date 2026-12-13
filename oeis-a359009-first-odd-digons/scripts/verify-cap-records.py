"""Check leaf coverage and positive exact cap evidence, in addition to replaying it."""
import json
from pathlib import Path
import sys


def demand(ok, description):
    if not ok:
        raise ValueError(description)


def main(box_record, crescent_records):
    n = 235
    first, second = (0,2), (18,140)
    expected_total = n*(n-1)//2
    a = json.loads(box_record.read_text())
    demand(a["n"]==n and tuple(a["base"])==first and tuple(a["large"])==second,
           "unexpected cap labels")
    demand(not a["failures"] and a["h0"]>0 and a["N"][0]>0,"unproved cap rectangle")
    offsets={i:i+1 for i in range(n-1)}
    skipped=set()
    for i,j,end,s in a["leaves"]:
        demand(i in offsets and offsets[i]==j and j<end<=n,"overlap, gap or bad leaf bound")
        offsets[i]=end
        exclusion=[p for p in (first,second) if p[0]==i and j<=p[1]<end]
        if s==0:
            demand(end==j+1 and exclusion==[(i,j)],"noncanonical excluded label")
            skipped.add((i,j))
        else:
            demand(s in (-1,1) and not exclusion,"unresolved leaf or parent not excluded")
    demand(skipped=={first,second} and all(e==n for e in offsets.values()),"incomplete cap coverage")
    b=[json.loads(l) for l in crescent_records.read_text().splitlines()]
    representatives={(0,2,18,140),(0,2,97,219)}
    demand(len(b)==2 and {tuple(x["small"]+x["large"]) for x in b}==representatives,
           "wrong reflected representatives")
    for x in b:
        demand(x["n"]==n and not x["failed"] and x["inside"]>=0 and x["outside"]>=0 and
               x["inside"]+x["outside"]==expected_total-2 and
               int(x["margin"])>0 and int(x["discriminantLower"])>0,
               "failed to establish a complete strict cap")
    print(f"PASS cap coverage: {len(a['leaves']):,} leaves, {expected_total-2:,} third circles per representative")


if __name__=="__main__":
    if len(sys.argv)!=3:
        raise SystemExit("usage: verify-cap-records.py CAP_BOX_PROPOSALS.json crescents.jsonl")
    main(Path(sys.argv[1]),Path(sys.argv[2]))
