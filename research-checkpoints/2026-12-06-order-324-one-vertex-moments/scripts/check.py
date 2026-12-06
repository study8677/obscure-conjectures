from model import model
from ast import literal_eval
from pathlib import Path
import json
def dot(a,b):return sum(x*y for x,y in zip(a,b))
p=Path(__file__).resolve().parents[1]/'certificates'
data=json.loads((p/'weights.json').read_text())
expected={(324,38,52),(324,41,43),(324,57,70)}
assert {literal_eval(key)[:3] for key in data}==expected
for key,(i,u) in data.items():
    t=literal_eval(key)
    E,e,C=model(t,i)
    assert len(u)==len(e) and all(type(z)is int for z in u)
    assert all(dot(x,u)>=0 for x in E)
    assert dot(e,u)<0
    print(t,'low' if i==0 else 'high','row','columns',len(E),'negative right side',dot(e,u))
print('three further order-324 spectra excluded')
