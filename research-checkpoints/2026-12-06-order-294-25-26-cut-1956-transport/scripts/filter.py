import ast,sys
n=m=0
for s in sys.stdin:
 n+=1
 a,b,*_=ast.literal_eval(s);a=dict(a)
 q,g,h=a.get(20,0),a.get(14,0),max(k for k,n in b)
 if h<=23 and (q,g) not in ((0,60),(22,60),(24,72),(26,73)):continue
 m+=1
 sys.stdout.write(s)
assert n==2799 and m==300
