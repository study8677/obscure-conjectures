"""Replay the six-side profile generator and exact certificates."""
from pathlib import Path
from tempfile import TemporaryDirectory
from collections import Counter
import json,os,subprocess,sys
from screen import solve
from final_screen import go
root=Path(__file__).resolve().parents[1]
with TemporaryDirectory()as tmp:
    tmp=Path(tmp);exe=tmp/'collect'
    opts=subprocess.check_output([sys.executable,'-BS',str(root/'scripts/options.py')])
    subprocess.run(['g++','-O2','-std=c++17',str(root/'scripts/collect.cpp'),'-o',str(exe)],check=True)
    (tmp/'profiles.txt').write_bytes(subprocess.check_output([str(exe)],input=opts))
    (tmp/'duals.json').write_bytes((root/'certificates/duals.json').read_bytes())
    here=Path.cwd()
    try:
        os.chdir(tmp)
        coarse=solve()
        (tmp/'survivors.txt').write_text(''.join(' '.join(map(str,z))+'\n' for z in coarse))
        final,cuts=go()
        observed={'coarse_profiles':len(coarse),'duals':len(json.loads((tmp/'duals.json').read_text())),
                  'cuts':dict(cuts),'survivors':dict(Counter(str(z[3])for z in final))}
    finally:
        os.chdir(here)
assert observed==json.loads((root/'certificates/census.json').read_text())
print(observed)
print('PASS: the six-side family reduced to level 9, 10, and 11; family remains open')
