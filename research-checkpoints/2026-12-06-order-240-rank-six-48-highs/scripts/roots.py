from root_data import root_data
A,s,H,V=root_data(7)
print(7,s,len(V))
for row in H+V: print(*row)
