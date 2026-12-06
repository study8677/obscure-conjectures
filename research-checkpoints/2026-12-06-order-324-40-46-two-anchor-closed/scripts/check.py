from model import problem, neighbor
from two import two_frame
from helpers import eval_box
from pathlib import Path
from collections import Counter
import gzip, hashlib, json, sys
cert = Path(__file__).resolve().parents[1]/'certificates'
meta = json.loads((cert/'replay-meta.json').read_text())
raw = Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(raw).hexdigest() == meta['sha256']
lines = raw.decode('ascii').splitlines()
assert len(lines) == 28759
weights = {}
for f in sorted(cert.glob('weights-*.json.gz')):
    shard = json.loads(gzip.decompress(f.read_bytes()))
    assert shard.keys().isdisjoint(weights)
    weights.update(shard)
counts = Counter()
tag = '40-46'
for index, line in enumerate(lines):
    kind, *args = weights.pop(str(index))
    _, S, anchors, ds, frame = problem(tag, line)
    counts[kind] += 1
    if kind == 'frame':
        u, v = args[0]
        assert eval_box(frame, u, v) > 0
    elif kind == 'neighbor':
        j, (u, v) = args
        assert 0 <= j < 4 and eval_box(neighbor(S, anchors, ds, frame, j), u, v) > 0
    else:
        assert kind == 'two'
        (i, j), tests = args
        assert 0 <= i < j < 4
        needed = {}
        for z in (0, 1):
            mat = two_frame(tag, line, (i,j), z)
            if mat is not None:
                needed[str(z)] = mat
        assert needed and needed.keys() == tests.keys()
        for k, mat in needed.items():
            u, v = tests[k]
            assert eval_box(mat, u, v) > 0
assert not weights and counts == meta['counts']
print('40/46', sorted(counts.items()), 'all surviving bases excluded exactly')
