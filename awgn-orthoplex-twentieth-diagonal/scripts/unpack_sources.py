#!/usr/bin/env python3
"""Materialize the complete pinned source set in a new empty directory."""
import gzip
import hashlib
import json
from pathlib import Path
import re
import sys
import tarfile
import tempfile

root = Path(__file__).resolve().parents[1]
dst = Path(sys.argv[1])
dst.mkdir(parents=True,exist_ok=True)
if not dst.is_dir() or next(dst.iterdir(),None) is not None:
    raise SystemExit('destination must be an empty directory')
pin = {}
for row in (root/'LEAN_SOURCES.sha256').read_text().splitlines():
    digest, name = row.split('  ',1)
    if name in pin or not re.fullmatch(r'[A-Za-z0-9_]+\.lean',name):
        raise SystemExit(f'invalid source manifest path: {name}')
    pin[name] = digest
manifest = json.loads((root/'sources'/'archive.json').read_text())
allhash = hashlib.sha256()
with tempfile.TemporaryFile() as compressed:
    for i, record in enumerate(manifest['parts']):
        name = f'lean-sources.tar.gz.{i:03}'
        if record['name'] != name:
            raise SystemExit('archive part ordering or name mismatch')
        b = (root/'sources'/name).read_bytes()
        if len(b)!=record['size'] or hashlib.sha256(b).hexdigest()!=record['sha256']:
            raise SystemExit(f'corrupted archive part: {name}')
        allhash.update(b)
        compressed.write(b)
    if allhash.hexdigest()!=manifest['sha256']:
        raise SystemExit('archive SHA256 mismatch')
    compressed.seek(0)
    seen = set()
    with gzip.GzipFile(fileobj=compressed) as raw, tarfile.open(fileobj=raw,mode='r|') as tf:
        for e in tf:
            p=e.name
            if not e.isfile() or p in seen or p not in pin:
                raise SystemExit(f'invalid archive member: {p}')
            b=tf.extractfile(e).read()
            if hashlib.sha256(b).hexdigest()!=pin[p]:
                raise SystemExit(f'source SHA256 mismatch: {p}')
            (dst/p).write_bytes(b)
            seen.add(p)
    if seen!=set(pin):
        raise SystemExit('incomplete Lean archive')
for exemplar in (root/'lean').glob('*.lean'):
    if (dst/exemplar.name).read_bytes()!=exemplar.read_bytes():
        raise SystemExit(f'visible source mismatch: {exemplar.name}')
print(f'PASS: materialized and hash-verified {len(seen)} Lean source files')
