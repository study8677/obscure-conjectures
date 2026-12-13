#!/usr/bin/env python3
"""Verify the identity and claimed scope of saved outer Lean transcripts."""
import hashlib
import json
from pathlib import Path
import re
import sys

base = Path(__file__).resolve().parents[1] / 'certificates'
sub = base / 'outer-lean-branches'
prefix = {
    'd20-outer-five-minimal.log': ('AWGNTwentiethOuterFiveCodimFiveClosed','AWGNTwentiethOuterFive'),
    'd20-outer-six-minimal.log': ('AWGNTwentiethOuterSixLowerGivenRankSeven','AWGNTwentiethOuterSix'),
}
def status(file, info):
    root,new = info
    b=(sub/file).read_bytes()
    lines=b.decode().splitlines()
    counts=re.fullmatch(re.escape(root)+r': (\d+) reachable local modules',lines[0])
    assert counts is not None
    total=int(counts[1])
    passes=[line for line in lines if line.startswith('PASS ')]
    assert len(passes)==total and len({x.split()[1] for x in passes})==total
    assert not any(line.startswith('FAIL ') for line in lines)
    assert lines[-1]==f'OVERLAY BUILD COMPLETE: {root}'
    scoped=[re.fullmatch(r'PASS ([A-Za-z0-9_]+) audited (\d+) local declarations',line)
            for line in passes if line.startswith(f'PASS {new}')]
    assert all(scoped)
    totals={m[1]:int(m[2]) for m in scoped}
    return {'file':file,'sha256':hashlib.sha256(b).hexdigest(),'root':root,
            'local_modules_in_transcript':total,'new_modules_of_this_stratum':len(totals),
            'new_declarations_of_this_stratum':sum(totals.values()),'root_declarations':totals[root]}
ledger={'scope':'Pinned completed overlay transcripts only; not a fresh Lean build or an audit of the full D20 statement.',
        'branches':[status(file,info) for file,info in prefix.items()]}
if sys.argv[1:]==['--generate']:
    print(json.dumps(ledger,indent=2,sort_keys=True))
else:
    assert not sys.argv[1:]
    assert ledger==json.loads((base/'outer-audit-ledger.json').read_text())
    print(f"PASS: {len(prefix)} outer-stratum Lean transcripts matched their pins and scoped counts.")

def check_root(root, *, suffix="", require_exact=False):
    extra=base/'overlay-integrations'
    row=json.loads((extra/(root+suffix+'.json')).read_text())
    b=(extra/(root+suffix+'.log')).read_bytes()
    lines=b.decode().splitlines()
    assert row['root']==root and row['log_sha256']==hashlib.sha256(b).hexdigest()
    total,reused,fresh=(row[k] for k in ('total_reachable_modules','reused_objects','fresh_strict_modules'))
    assert total==reused+fresh
    assert lines[0]==f'{root}: {total} total modules; {reused} archived or local reusable objects; {fresh} strict recompiles.'
    assert lines[-1]==f'OVERLAY BUILD COMPLETE: {root}'
    assert not any(l.startswith('FAIL ') for l in lines)
    assert len({l.split()[1] for l in lines if l.startswith('PASS ')})==fresh
    assert f"PASS {root} audited {row['root_local_declarations_audited']} local declarations" in lines
    if require_exact:
        assert row.get('source_exact') is True
        assert f'Exact fingerprint on {reused} chosen archived objects before checking all transitive dependencies.' in lines
        assert f'Transitively exact loaded outputs: {total}; {fresh} new stamps; requested root exact: True.' in lines
    scope = "exact-source" if require_exact else "reconstructed"
    print(f'PASS: {root} {scope} root transcript matches its pin and {fresh} fresh module count.')

if not sys.argv[1:]:
    check_root('AWGNTwentiethOuterFiveCodimFiveClosed', require_exact=True)
    check_root('AWGNTwentiethOuterSevenDiagonalActualClosed')
    check_root('AWGNTwentiethOuterCompleteEnergy')
    check_root('AWGNTwentiethOuterCompleteEnergy', suffix=".exact", require_exact=True)
    check_root('AWGNTwentiethOuterRankNineComplete', suffix=".exact", require_exact=True)
