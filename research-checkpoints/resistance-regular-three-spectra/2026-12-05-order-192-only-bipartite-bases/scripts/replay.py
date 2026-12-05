"""Check the exact cancellation in the order-12 Frobenius bound."""
from pathlib import Path
from sys import argv
import json
def calc():
    # T: number of half-integral projections; c: number of sign pairs
    # with negative sets intersecting in two positions.
    checks=0
    for T in range(0,145,2):
        for c in (0,T*(T-1)//2):
            for m in (0,66):
                b2=T*T+3*T+2*c
                diag_sq=12*(14-T)**2+32*T*(14-T)+16*b2
                twice_f_sq=80*T+32*c+576-12*(T-2)**2
                fX=(T-2)*(72-T)-2*((12-T//2)*4*T+b2)
                twice_X_sq_bound=2*(72-T)-m
                upper=diag_sq+twice_f_sq+16*fX+32*twice_X_sq_bound
                assert upper==5184-224*T-32*m
                margin=(168+4*T)**2-5*upper
                assert margin==16*T*T+2464*T+160*m+2304 and margin>0
                checks+=1
        # The dependence is affine in c and m, so endpoint identity
        # checks cover all intermediate integer values for this T.
    return dict(half_row_count_at_most=144,rank_at_most=5,trace=[168,4],
                trace_square_upper=[5184,-224,-32],
                rank_test_margin=[2304,2464,16,160],endpoint_checks=checks)
if __name__=='__main__':
    c=calc()
    if argv[1:]==['--emit']:print(json.dumps(c,separators=(',',':')))
    else:
        assert c==json.loads((Path(__file__).parent.parent/'certificates/frobenius.json').read_text())
        print('Order 12 fails the exact rank-5 Frobenius bound; no nonbipartite base remains.')
