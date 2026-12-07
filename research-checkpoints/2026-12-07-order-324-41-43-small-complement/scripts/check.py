rows=[]
for m in range(25,29):
    Delta=m-25
    upper=m//2 if Delta<=1 else (m+3*Delta-1)//2
    assert upper<m-9
    rows.append((m,upper,m-9))
assert rows==[(25,12,16),(26,13,17),(27,16,18),(28,18,19)]
print(rows)
