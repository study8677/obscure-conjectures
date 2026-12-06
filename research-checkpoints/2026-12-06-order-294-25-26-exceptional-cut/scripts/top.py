from orbits import orb
from bounds_cb import bounds
for m in (16,14):
    for p,n in orb(m):
        tab,left=bounds(m,p)
        assert not left
        print('Maximum high-degree star impossible:',m,p,n,tab['stars'])
