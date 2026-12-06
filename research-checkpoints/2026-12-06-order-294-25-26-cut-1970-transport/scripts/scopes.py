from cut1970_struct import excluded as first
from higher_scope import excluded as higher
from cut1970_cap19extra import excluded as cap19
def excluded(H,L):
    return (first(H,L) or higher(H,L) or cap19(H,L)
           or (dict(H)=={14:21,16:86,20:15} and max(dict(L))<=13))
