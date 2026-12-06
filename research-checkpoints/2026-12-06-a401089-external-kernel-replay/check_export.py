import json
import sys

targets = [
    "A401089.PentagonCardinality.a401089",
    "A401089.PentagonCardinality.a401089_at_phase",
    'A401089.SourceFormula.odd_formula',
    'A401089.SourceFormula.residues_two_four',
    'A401089.SourceFormula.residue_six',
    'A401089.SourceFormula.residue_zero',
    'A401089.SourceFormula.source_cases_exhaustive',
]
names = {0: ''}
theorems = {}
axioms = set()
with open(sys.argv[1], encoding='utf-8') as f:
    first = json.loads(next(f))['meta']
    assert first['lean']['version'] == '4.36.0'
    for line in f:
        o = json.loads(line)
        if 'in' in o:
            x = o['str'] if 'str' in o else o['num']
            i = o['in']
            assert i not in names and x['pre'] in names
            prefix = names[x['pre']]
            names[i] = (prefix + '.' if prefix else '') + str(x.get('str', x.get('num')))
        if 'thm' in o:
            thm = o['thm']
            assert 'type' in thm and 'value' in thm
            name = names[thm['name']]
            assert name not in theorems
            theorems[name] = thm
        if 'axiom' in o:
            axioms.add(names[o['axiom']['name']])
assert axioms <= {"propext", "Classical.choice", "Quot.sound"}, axioms
print('Lean exporter commit:', first['lean']['githash'])
print('Exported axioms:', ', '.join(sorted(axioms)))
for name in targets:
    assert name in theorems, name
    print('Exported proof:', name)
