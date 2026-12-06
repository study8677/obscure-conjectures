J,k=14,12
required=k*14-42+(14-(k-5))
big=16-4
small=2+1+11-4
assert 6*big+6*small<required
c=(4+2*k-14)//2
assert c==7 and J-(c+1)>=2
small=0+1+11-4
assert 7*big+5*small<required
print(f'initial mixed frame sum {6*big+6*(2+1+11-4)} < {required}; every high needs seven massive lows')
print(f'pair capacity {c}; at most seven massive lows total; final mixed sum {7*big+5*small} < {required}')
