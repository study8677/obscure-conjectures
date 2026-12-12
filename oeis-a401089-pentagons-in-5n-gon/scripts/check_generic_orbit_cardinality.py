"""Independent enumeration of the generic positive dihedral templates."""
def template(a,u):
    return u,4*a-u,6*a-u,5*a,2*a+u


def direct(a):
    out = set()
    for u in range(a,2*a+1,2):
        b = template(a,u)
        for reversed_ in (False,True):
            r = b[::-1] if reversed_ else b
            for k in range(5):
                out.add(r[k:]+r[:k])
    return out


def coded(a):
    out = []
    for i in range(5*a):
        t,phase = divmod(i,5)
        u = a+t+(t%2)
        b = template(a,u)
        sign = -1 if t%2 else 1
        out.append(tuple(b[(sign*(j-phase))%5] for j in range(5)))
    return out


if __name__ == '__main__':
    total=0
    for a in range(1,151):
        listing = coded(a)
        assert len(listing)==len(set(listing))==5*a
        assert set(listing)==direct(a)
        total += len(listing)
    print(f'{total} distinct tuple codes checked for 150 even-size parameters')
