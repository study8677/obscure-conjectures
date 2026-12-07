"""Replay the final complete K5,23 host search and preceding exact cuts."""
from pathlib import Path
import json,runpy
from columns import scan
root=Path(__file__).resolve().parents[1]
prev=root.parent/'2026-12-07-order-324-42-43-exclude-side-25'
Q=runpy.run_path(str(prev/'scripts/check.py'),run_name='__side_25_replay__')
assert Q['Q']['rows']==[[23,115,14],[23,115,15],[25,119,14],[25,121,14],[25,123,14],[25,125,14]]
out,summary=scan()
z={'partitions':len(summary),'nodes':sum(r[2].get('nodes',0)for r in summary),
   'integer_rank_tests':sum(r[2].get('ranks',0)for r in summary),'survivors':len(out)}
assert z==json.loads((root/'certificates/census.json').read_text())
assert not out
print('PASS: the order-324 degree-42/43 rank-five spectral row is excluded')
