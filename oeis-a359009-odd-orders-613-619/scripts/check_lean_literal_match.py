#!/usr/bin/env python3
"""Compare every integer certificate datum to the checked Lean literals."""
import json
from pathlib import Path
import re

ROOT=Path(__file__).resolve().parent.parent
def need(ok, name):
    if not ok: raise ValueError(f"Lean/certificate mismatch in {name}")
def ints(s):
    return list(map(int,re.findall(r"-?\d+",s)))

for n in (613, 615, 617, 619):
    name=f"Order{n}"
    p=json.loads((ROOT/"certificates"/f"odd{n}-windows.json").read_bytes())
    need(p["n"]==n,name)
    base=(ROOT/"lean"/f"{name}Root.lean").read_text()
    for fn,k in (("S","scale"),("K","K"),("lo","lo"),("hi","hi")):
        need(int(re.search(rf"(?m)^def {fn} : Int := (-?\d+)$",base)[1])==p[k],(n,fn))
    table=base.split("def ar : Array V := #[\n",1)[1].split("\n]",1)[0]
    need(ints(table)==[v for xy in p["table"] for lr in xy for v in lr],(n,"table"))
    rows={}
    for f in (ROOT/"lean").glob(f"{name}Cuts*.lean"):
        for d,s in re.findall(r"(?m)^def row(\d+) : Array Cut := #\[(.*)\]$",f.read_text()):
            need(int(d) not in rows,(n,"duplicate cut row",d))
            rows[int(d)]=ints(s)
    need(rows=={d:[v for q in row for v in q] for d,row in enumerate(p["cuts"],1)},(n,"cuts"))
    entries={}
    for f in (ROOT/"lean").glob(f"{name}Residual*.lean"):
        for d,s in re.findall(r"def witnesses(\d+) : List \(Resid \d+\) := \[(.*?)\]",f.read_text(),re.S):
            for e,i,kind,args in re.findall(r"⟨(\d+),(\d+),ResidualCertificate\.(\w+)([^\n]*)",s):
                key = tuple(map(int,(d,e,i)))
                need(key not in entries,(n,"duplicate witness",key))
                head=args.split(" (by decide",1)[0]
                payload=head.split(" : ",1)[0]
                entries[key]=(kind,ints(payload),re.findall(r"\b(?:true|false)\b",payload))
    seen={}
    for d,e,i,A,B,k,w in p["cases"]:
        key=d,e,i
        need(key not in seen,(n,"duplicate numeric key",key))
        if k=="identical": values=[]
        elif k=="third": values=A+B+w
        elif k=="disjoint": values=A+B
        elif k=="gridLeft": values=A+B+[w[0][1],w[1][1]]
        elif k=="gridRight": values=B+A+[w[0][1],w[1][1]]
        else: raise ValueError(k)
        bools=[str(x[0]).lower() for x in w] if k in ("gridLeft","gridRight") else []
        seen[key]=("separated" if k=="disjoint" else k,values,bools)
    need(entries==seen,(n,"witnesses"))
    print(f"{n}: {len(rows)} cut rows and {len(entries)} residual literals match")

# Check the executable partitioned lookup against all canonical JSON-matched rows.
def need_compact(b):
    if not b: raise ValueError("compact root lookup does not match canonical rows")

def verify_compact(path,n):
    s=path.read_text()
    raw=re.search(r'^def ar : Array V := #\[(.*?)^\]',s,re.S|re.M);need_compact(raw is not None)
    bit=r'⟨⟨\(-?\d+\),\(-?\d+\)⟩,⟨\(-?\d+\),\(-?\d+\)⟩⟩'
    def rows(s):
        stripped=''.join(s.split())
        result=re.findall(bit,stripped)
        need_compact(','.join(result)==stripped)
        return result
    whole=rows(raw[1])
    need_compact(len(whole)==n+1)
    parts=re.findall(r'^def tabPart(\d+) : Array V := #\[(.*?)\]$',s,re.M)
    count=(n+16)//16
    need_compact(len(parts)==count)
    for i,(j,txt) in enumerate(parts):
        need_compact(str(i)==j)
        need_compact(rows(txt)==whole[16*i:16*(i+1)])
    pref='def tab (j : Nat) : V :='
    need_compact(s.count(pref)==1)
    lookup=s.split(pref,1)[1].strip('\n').split('\n')
    expected=[f'  if j < {n+1} then','    match j/16 with']
    expected.extend(f'    | {i} => tabPart{i}[j%16]!' for i in range(count))
    expected+=['    | _ => ar[j]!','  else ar[j]!']
    need_compact(lookup[:len(expected)]==expected)
    need_compact(not lookup[len(expected)].lstrip().startswith(('else','|')))
    print(f'{n}: all {len(whole)} enclosure rows, {len(parts)} exact partitions and lookup branches match',flush=True)


for n in (613, 615, 617, 619):
    verify_compact(ROOT / 'lean' / f'Order{n}Root.lean', n)
