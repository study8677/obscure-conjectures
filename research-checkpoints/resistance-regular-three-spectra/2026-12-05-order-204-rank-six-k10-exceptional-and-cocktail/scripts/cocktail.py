"""Verify the finite distance and triangle arithmetic for the CP(7) argument."""
from fractions import Fraction
from itertools import product
import json

required = {(d, edge) for d, edge in product(range(8), range(2))
            if abs(edge - (Fraction(7, 2) - d)) <= 1}
assert required == {(2, 1), (3, 0), (3, 1), (4, 0)}
rows = [(a, b, 19-a-b) for a, b in product(range(20), repeat=2)
        if 19-a-b >= 0 and 2*a+3*b+4*(19-a-b) == 70]
assert rows == [(0, 6, 13), (1, 4, 14), (2, 2, 15), (3, 0, 16)]
max_odd = max(b for a, b, c in rows)
assert not any(size <= max_odd and 20-size <= max_odd for size in range(1, 20))
degree, = (a for a, b, c in rows if b == 0)
required_edges = 145 - (12*11//2-6) - 10*6
available_edges = 10*degree//2
assert (required_edges, available_edges) == (25, 15)
print(json.dumps(dict(distance_edge_pairs=sorted(required), distance_rows=rows,
                      max_opposite_parity=max_odd, induced_degree=degree,
                      required_edges=required_edges, edge_cap=available_edges)))
