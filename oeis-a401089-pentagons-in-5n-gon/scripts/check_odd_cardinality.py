"""Validate the odd pentagon formula against exact cyclotomic enumeration."""
from count_exact import full


def check_integer_codes(n):
    M = (3*n+1)//2
    expected = {(s,e) for e in range(n,(5*n+1)//2) for s in range(2*n) if (s-e)%2 == 0}
    coded = []
    for i in range(n*M):
        q,r = divmod(i,n)
        e = n+q
        s = 2*r+e%2
        assert s//2 + n*(e-n) == i
        coded.append((s,e))
    assert len(set(coded)) == len(coded) == len(expected) == n*M
    assert set(coded) == expected
    return len(coded)


if __name__ == '__main__':
    code_count = sum(check_integer_codes(n) for n in range(1,120,2))
    examples = [*range(1,32,2),35,39,45,49]
    results = [(n,full(n)) for n in examples]
    assert all(actual==n*(3*n+1)//2 for n,actual in results)
    print(f'{code_count} bijective integer codes; {len(examples)} independent whole counts; last {results[-1]}')
