N=100
sizes=[12*j for j in range(N//12+1)]
assert N not in sizes and N%12==4
print("K12 components can cover multiples of 12 only:",N,"% 12 =",N%12)
