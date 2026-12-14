#!/usr/bin/env python3
"""Verify the exact interval cuts, 170 residual keys and the surviving seed."""
from pathlib import Path
import hashlib, json, re, subprocess, sys, tempfile
root=Path(__file__).resolve().parent.parent
assert __debug__, "Do not disable assertions"
def read_cut_row(d):
    module=root/'lean'/f'RecoveredRow{d:03}.lean'
    lines=module.read_text(encoding='utf-8')
    m=re.search(rf'^def cuts{d:03} : List Cut := \[\n(.*?)^\]', lines, re.MULTILINE | re.DOTALL)
    assert m, f'No exact cut-row literal: {module.name}'
    body=m.group(1)
    q=r'\(([0-9]+),([0-9]+),([0-9]+),([0-9]+)\)'
    assert re.fullmatch(r'\s*'+q+r'(?:,\s*'+q+r')*\s*', body)
    out=[list(map(int,z)) for z in re.findall(q,body)]
    assert len(out)==578-d
    assert all(0<=k<=578 for row in out for k in row)
    return out
cases=json.loads((root/'certificates'/'normalized-shell-residual-cases.json').read_text(encoding='utf-8'))
assert len(cases)==170
def numeric_or_null(v):
    return v is None or type(v) is int or isinstance(v,list) and all(numeric_or_null(x) for x in v)
for c in cases:
    assert set(c)=={'lengths','phase_slot','labels','class','evidence'}
    assert c['class'] in {'blocker','third','pending'}
    assert numeric_or_null([c['lengths'],c['phase_slot'],c['labels'],c['evidence']])
data={'order':1155,'first_d':1,'last_d':577,'scale':10**29,
      'normalized_slots':96_383_234,'identical_labels_omitted':577,
      'cuts':[read_cut_row(d) for d in range(1,578)],'cases':cases}
raw=(json.dumps(data,separators=(',',':'))+'\n').encode('utf-8')
assert hashlib.sha256(raw).hexdigest()=='e8704442599d374ec17aaae2b7a6d385b307f2bf765f783fda1867c2af7a8e8c'
def run(script, *args):
    proc=subprocess.run([sys.executable,'-B',str(root/'scripts'/script),*args],check=True,text=True,capture_output=True)
    print(proc.stdout.strip())
    return json.loads(proc.stdout)
with tempfile.TemporaryDirectory() as tmp:
    cert=Path(tmp)/'normalized-shell-rebuilt.json'
    cert.write_bytes(raw)
    a=run('rebuild_count.py','--baseline',str(root),'--verify-certificate',str(cert))
    b=run('replay_integer_shell.py',str(cert))
assert a['replayed_without_search'] is True
assert a['normalized_slots']==96_383_234 and a['tally']=={'blocker':163,'no_cross':0,'pending':1,'third':6}
assert a['candidate_labels']==[[[0,22],[214,1153]]]
assert a['seed_replay']['proved_digon_lower_bound']==2310 and a['seed_replay']['foreign_circles']==666_433
assert b['checked_length_pairs']==166_753 and b['errors']==[]
print('PASS: independent exact certificate replay')
