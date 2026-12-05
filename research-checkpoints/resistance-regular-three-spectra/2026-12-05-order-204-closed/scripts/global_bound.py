"""Exact integer consequences of the mixed-edge and spectral star bounds."""
from fractions import Fraction
from json import dumps

hi, lo, n, lam = 112, 92, 204, 24
assert hi + lo == n
cut_upper = Fraction(lam*hi*lo, n)
even_upper = 2 * (cut_upper // 2)
z_min = (12*hi-even_upper+1)//2
host_incidence, attach_min = 12, 2
host_rayleigh = 2 + (host_incidence-2) - 1
eigen_above_seven = sum(m for eig, m in [(24,1),(21,6),(7,50),(0,147)] if eig > 7)
z_max = (host_incidence-2*attach_min)*eigen_above_seven
assert (even_upper, host_rayleigh, z_min, z_max) == (1212, 11, 66, 56)
assert host_rayleigh > 7 and z_max < z_min
print(dumps(dict(mixed_cut_bound=str(cut_upper), even_cut_max=even_upper,
                 marked_minimum=z_min, host_rayleigh_floor=host_rayleigh,
                 host_cap=eigen_above_seven, marked_maximum=z_max)))
