#!/usr/bin/env python3
"""Replay degree caps and the forced near-complete incidence budgets."""
for b in (12,14):
    assert max(s+9*(b-s+1) for s in (11,13,15))<84
    assert 6*9+4*7<84
    assert 7*9+3*7==84
    ell=[l for l in range(10) if 84<=9*7+2*l+3*(b-9)]
    assert ell and min(ell)>=3 and b-9<7
    print(f"{b=} min_degree_nine_sites_in_block={min(ell)} omitted_site_capacity={b-9}")
