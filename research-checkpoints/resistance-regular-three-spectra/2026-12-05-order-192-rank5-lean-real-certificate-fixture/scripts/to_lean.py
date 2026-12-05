"""Regenerate the Lean instance from one real certificate and generator row."""
import json,sys
from pathlib import Path
from verify_lp import prep
from certify_frames import constraints,verify
src,proof=sys.argv[1:]
row_index,raw=Path(src).read_text().split('\t',1)
idx,ans=json.loads(Path(proof).read_text())
assert int(row_index)==idx==1400 and len(ans)==1
J,mode,p=ans[0]
B,groups=prep(raw)
assert mode=='F' and groups==[tuple(J)]
E,U,K=constraints('192_21_22_5',B,state=J)
assert not U and verify((E,U,K),p) and K==45
A=[[r.get(i,0) for i in range(K)] for r,b in E]
rhs=[b for r,b in E]; W=[0]*len(E)
for i,z in p:
    W[i]=z
assert len(E)==22
def vec(x):return '#['+', '.join(map(str,x))+']'
print('import Lean')
print('\nnamespace RankFiveRealFixture\n')
print(f'def matrix : Array (Array Int) := #[\n  '+',\n  '.join(vec(r) for r in A)+'\n]')
print('def rhs : Array Int := '+vec(rhs))
print('def multipliers : Array Int := '+vec(W))
print(f'def rowCount : Nat := {len(E)}')
print(f'def columnCount : Nat := {K}')
print('\nend RankFiveRealFixture')
print("""
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let localNames := env.constants.foldStage2
    (fun ns name _ => if env.isImportedConst name then ns else ns.push name) (#[] : Array Name)
  let permitted : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for n in localNames do
    for a in (← collectAxioms n) do
      unless permitted.contains a do
        throwError "Nonstandard data assumption {a} in {n}"
  logInfo m!"Recursively audited {localNames.size} local declarations."
""",end='')
