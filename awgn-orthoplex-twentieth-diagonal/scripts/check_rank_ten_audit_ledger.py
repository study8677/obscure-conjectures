#!/usr/bin/env python3
"""Verify saved Lean transcript identity; does not run Lean or prove geometry."""
import hashlib
import json
from pathlib import Path
import re

base=Path(__file__).resolve().parents[1]/'certificates'
sub=base/'lean-branches'
data=json.loads((base/'rank-ten-audit-ledger.json').read_text())
seen=set()
for row in data['branches']:
    assert row['file'] not in seen
    assert re.fullmatch(r'[A-Za-z0-9_-]+\.log',row['file'])
    seen.add(row['file'])
    b=(sub/row['file']).read_bytes()
    assert hashlib.sha256(b).hexdigest()==row['sha256']
    lines=b.decode().splitlines()
    assert not any(line.startswith('FAIL ') for line in lines)
    assert f"OVERLAY BUILD COMPLETE: {row['root']}" in lines
    assert f"PASS {row['root']} audited {row['root_local_declarations']} local declarations" in lines
census=(base/'profile-census.json').read_bytes()
assert hashlib.sha256(census).hexdigest()==data['profile_census_sha256']
decoded=json.loads(census)
assert len(decoded['remaining_after_footprints'])==0 and decoded['profiles']==120
print(f"PASS: {len(seen)} saved Lean branch transcripts and the rank-ten census matched their pins.")

# The final rank-ten integration is distinct from its six most recent
# branch transcript pins. This validates the saved report, not the proofs.
root='AWGNTwentiethRankTenComplete'
integration=base/'overlay-integrations'
row=json.loads((integration/(root+'.json')).read_text())
blob=(integration/(root+'.log')).read_bytes()
assert row['root']==root and hashlib.sha256(blob).hexdigest()==row['log_sha256']
lines=blob.decode().splitlines()
total,reused,fresh=(row[key] for key in ('total_reachable_modules','reused_objects','fresh_strict_modules'))
assert total==reused+fresh
assert lines[0]==f'{root}: {total} total modules; {reused} archived or local reusable objects; {fresh} strict recompiles.'
assert lines[-1]==f'OVERLAY BUILD COMPLETE: {root}'
assert not any(line.startswith('FAIL ') for line in lines)
assert len({line.split()[1] for line in lines if line.startswith('PASS ')})==fresh
assert f"PASS {root} audited {row['root_local_declarations_audited']} local declarations" in lines
print(f'PASS: rank-ten integrated root transcript matches its pin and {fresh} fresh module count.')
