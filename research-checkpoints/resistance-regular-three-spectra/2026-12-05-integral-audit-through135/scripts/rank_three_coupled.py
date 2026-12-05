from fractions import Fraction
from itertools import combinations_with_replacement,product
import ast,json,sys
from rank_three_high_basis import search

def solve(columns,rhs,n):
    M=[[Fraction(x) for x in rs]+[Fraction(b)] for rs,b in zip(zip(*columns),rhs)]
    row=0; lead=[]
    for j in range(len(columns)):
        p=next((i for i in range(row,len(M)) if M[i][j]),None)
        if p is None:continue
        M[row],M[p]=M[p],M[row]
        d=M[row][j];M[row]=[x/d for x in M[row]]
        for i in range(len(M)):
            if i!=row and M[i][j]:
                t=M[i][j];M[i]=[x-t*y for x,y in zip(M[i],M[row])]
        lead.append(j);row+=1
    if any(not any(r[:-1]) and r[-1] for r in M):
        return 'INCONSISTENT',[]
    free=[j for j in range(len(columns)) if j not in lead]
    if len(free)>2:return 'TOO_MANY_FREE',free
    system=[(k,[str(M[i][j]) for j in free],str(M[i][-1])) for i,k in enumerate(lead)]
    for vals in product(range(n+1),repeat=len(free)):
        leadvals=[M[k][-1]-sum(M[k][j]*x for j,x in zip(free,vals)) for k in range(len(lead))]
        if all(x.denominator==1 and 0<=x<=n for x in leadvals):
            return 'RETAIN',[free,vals,system]
    return 'NO_NONNEGATIVE_INTEGER',[free,system]

def analyze(row,j):
    n,d,e,roots,ms,H=row
    a=search(row,j)
    if a.get('unhandled'):return 'RETAIN',a
    S=a['scale'];h=a['diag'][1]
    tests=[];opens=0
    for (x,y,z),_,P in a.pop('open'):
        G=((h,x,y),(x,h,z),(y,z,h))
        types=[]
        for c,V in enumerate(P):
            normalized={w if next(x for x in w if x)>0 else tuple(-x for x in w) for w in map(tuple,V)}
            types.extend((c,w) for w in sorted(normalized))
        ij=list(combinations_with_replacement(range(3),2))
        cols=[[1-c,c,*[w[i]*w[j] for i,j in ij]] for c,w in types]
        s,r=solve(cols,[n-H,H,*[S*G[i][j] for i,j in ij]],n)
        tests.append([[x,y,z],types,s,r])
        opens+=s in ('RETAIN','TOO_MANY_FREE')
    a['coupled']=tests
    return ('RETAIN' if opens else 'CLOSED'),a
if __name__=='__main__':
    row=ast.literal_eval(sys.argv[1]) if len(sys.argv)>1 else (99,15,16,(3,11,18),(3,21,74),87)
    st,cert=analyze(row,row[3][0])
    print(json.dumps([row,st,cert],separators=(',',':')))
