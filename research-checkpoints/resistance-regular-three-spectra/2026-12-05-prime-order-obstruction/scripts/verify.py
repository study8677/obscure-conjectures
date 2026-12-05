from math import isqrt

def divisors(t):
    for r in range(1, isqrt(t)+1):
        if t%r==0:
            yield r
            if r*r!=t:
                yield t//r

identities = prime_orders = modular_cases = 0
for n in range(5, 302, 2):
    p = all(n%i for i in range(2,isqrt(n)+1))
    prime_orders += p
    for x in range(1, (n-3)//2+1):
        for y in range(x+1, n-1-x):
            j=n-1-x-y
            assert j>=1 and 2*x<=n-3
            v=(n-3)*(2*x*(n-x)-n*j)-2*n*x*y
            assert v==-2*x*(2*n-3*x)-n*j*(n-2*x-3)
            assert v<0
            identities += 1
            if not p:
                continue
            for r in divisors(x*y):
                if not 2*r<=n-3:
                    continue
                twice_k=j+x*y//r
                if twice_k%2:
                    continue
                D=n*(n-2*twice_k)
                if D<=0 or isqrt(D)**2==D:
                    continue
                modular_cases += 1
                # alpha=(n-sqrt(D))/2 < x iff this strict test holds.
                assert D <= (n-2*x)**2
print(f"{identities} exact identity checks and {modular_cases} modular candidates in {prime_orders} prime orders")
