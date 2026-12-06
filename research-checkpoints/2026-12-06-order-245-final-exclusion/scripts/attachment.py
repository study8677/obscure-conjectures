from math import comb
h,N,E,W=40,30,33,28
for k in range(17):
    q=h-k
    fbound=N-q
    if fbound<0:
        print(k,'too many common highs',q)
        continue
    slack=48-3*k
    for s in range(q+1):
        if (q-s)%2: continue
        p=(q-s)//2
        if q+s>28: continue
        one_max=p+s; double_min=2*p
        for f in range(fbound+1):
            j=k-f
            if j*(W-one_max-k+1)>slack: continue
            # Each single has at most (k-1)-(W-one_max)+individual deficit
            # missing neighbors within the k marked lows; total deficit <= slack.
            missing_upper=j*(k-1-W+one_max)+slack
            if missing_upper<0: continue
            if j*f-missing_upper > f*(W-double_min): continue
            high=comb(q,2)-p
            B=j*one_max+f*q
            mx=high+(B+k*W)//2
            print('triangle bound',k,s,f,mx,'required',636-k)
            assert mx<636-k
    print(k,'attached mark excluded')
