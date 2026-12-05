# Order 192: 35 of 47 necessary spectra excluded

This is a partial finite checkpoint, not an exclusion of order 192.
Both exact spectra enumerators give 47 necessary candidates.
Eleven fail the simple-projector test, all 22 rank-two/rank-three
candidates are excluded, one rank-four candidate closes by
capped Gram projection and exact witnesses, and one rank-seven
candidate fails the parity count. Twelve remain.

For degrees 17 and 18 and positive roots 4,12,20, the diagonal
Laplacian cubic gives, at each high vertex, 161 minus its number
of low neighbors equal to twice its triangle count. The low
neighbor count is odd. In the rank-seven case all 188 high vertices
therefore meet the low class, which has four vertices of degree
17 and can supply at most 68 incidences. See `parity_192.py` for
the exact calculation.

For the rank-two degrees 20/22 with roots 3,16,24, the residual
supports after conditional pruning leave three rational moment
systems. The verifier enumerates all 7,335, 7,255 and 7,255
integer populations respectively. For every population there
is a row whose degree and required projected neighbor sum
violate the exact directional range computed from its allowed
neighbor counts. This replay uses integer arithmetic after
exact rational elimination; there are no untested moment
solutions in these supports.

Run `bash replay.sh` from a disposable checkout with C++17,
Python 3 and SymPy. It builds both arithmetic spectra screens,
enumerates the corresponding Gram basis rows and replays
the integer witnesses and conditional support cover. It creates
temporary generated files in this checkout. No Lean or
independent Codex review is claimed.
