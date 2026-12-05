from root_data import root_data,dot,matvec
A,s,H,R=root_data(7)
z=(0,0,0,0,0,1,0)
V=[a for a in R if dot(z,a)==1]
assert len(V)==27
print(*(sum(1<<j for j,b in enumerate(V) if dot(a,matvec(A,b))==1) for a in V))
