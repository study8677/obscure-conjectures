h,W,N=23,16,17
for k in (1,3,5):
    assert h-k>N
    print(k,'paired tips exceed nonedge cap')
k=7;q=h-k
assert (q+2)+1-2>h-k # a singleton high at this host forces smaller k
assert (k-(N-q))*(W-(q//2+k-1))>15-k
print(k,'minimum deficit of singles', (k-(N-q))*(W-(q//2+k-1)), 'budget',15-k)
k=9;q=h-k
assert (q+2)+1-2>h-k
d=W-(q//2+k-1)
assert d==1 and k-(N-q)==15-k==6
assert q+6>W
print(k,'double low adjacent to six single lows exceeds mixed cap:',q+6,W)
