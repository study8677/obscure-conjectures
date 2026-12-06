import json
import sys
from pathlib import Path

c = json.loads(Path(sys.argv[1]).read_text())
assert c["high_vertices"] + c["low_vertices"] == c["order"] == 294
spectrum = c["laplacian_eigenvalues_and_multiplicities"]
assert spectrum == [[0,1],[3,8],[21,76],[28,209]]
assert sum(m for _, m in spectrum) == c["order"]
assert sum(l*m for l,m in spectrum) == 26*c["high_vertices"]+25*c["low_vertices"]
assert c["gram_shift"] == 28 and c["threshold"] == 7
allowed = sum(m for l, m in spectrum if c["gram_shift"] - l > c["threshold"])
assert allowed == c["expected_positive_directions_allowed"] == 9
assert c["high_minimum_induced_degree"] + 2 > c["threshold"]
small = c["ordinary_small_components"]
assert small == {"K7":7,"K9":9,"K11":11,"K13":13,"line_graph_K5":10,"line_graph_octahedral":12}
profiles = c["exceptional_mixed_degree_profiles"]
assert sorted(profiles)==sorted([[0,10,0,0],[0,0,0,7],[0,0,0,8],[0,3,0,9],[0,0,0,10],[0,0,0,12]])
sizes = list(small.values()) + [sum(x) for x in profiles]
host_degrees = c["paired_port_host_degrees"]
assert host_degrees == [8,12]
for degree in host_degrees:
    assert degree*(degree-c["threshold"]) > 0
# Type (cost, vertices) for each component. t may be one in this relaxation.
# t above the budget is already forbidden, independently of all other blocks.
types = [(1,n) for n in sizes] + [
    (t,degree*t) for degree in host_degrees for t in range(1,allowed+1)
]
cap = [0]*(allowed+1)
for n in range(1,allowed+1):
    cap[n] = max(cap[n-cost]+size for cost,size in types if cost<=n)
required = (c["high_vertices"] + max(sizes+host_degrees)-1)//max(sizes+host_degrees)
assert cap[-1] == c["expected_max_high_vertices_under_budget"] == 117
assert required == c["expected_positive_directions_required"] == 10
assert c["high_vertices"] > cap[-1] and required > allowed
print(f"Exact capacity: {allowed} positive directions cover at most {cap[-1]} highs; {c['high_vertices']} highs require {required}.")
