"""Extract only the specifically enumerated, byte-verified source snapshot."""
from pathlib import Path,PurePosixPath
from io import BytesIO
from zipfile import ZipFile
import sys,hashlib,json,re
d=Path(sys.argv[1])
d.mkdir(parents=True,exist_ok=False)
s=Path(__file__).resolve().parents[1]/'sources'
m=json.loads((s/'manifest.json').read_text())
assert m['parts']==[f'candidate-{i:02}.part' for i in range(len(m['parts']))]
raw=b''.join((s/p).read_bytes() for p in m['parts'])
assert hashlib.sha256(raw).hexdigest()==m['zip_sha256']
with ZipFile(BytesIO(raw)) as z:
    assert set(z.namelist())==set(m['files']) and len(z.namelist())==len(m['files'])
    for p,h in sorted(m['files'].items()):
        assert re.fullmatch(r'(?:[A-Za-z0-9]+\.lean|lean-toolchain|scripts/[A-Za-z0-9_.]+\.(?:py|inc))',p)
        b=z.read(p)
        assert hashlib.sha256(b).hexdigest()==h
        f=d.joinpath(*PurePosixPath(p).parts)
        f.parent.mkdir(parents=True,exist_ok=True)
        f.write_bytes(b)
print(len(m['files']),'exact source files unpacked')
