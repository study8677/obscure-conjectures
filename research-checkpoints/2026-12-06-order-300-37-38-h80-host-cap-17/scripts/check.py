from fractions import Fraction as F
from pathlib import Path
import json,sys
# Pure weight-18 host: selected nonadjacent residuals and clique means.
diag=F(23,19); same=F(4,19); cross=-F(15,19)
assert 3*diag+6*cross<0
assert diag*(same+1/F(4))<cross*cross
assert 20-16+2==6
# Attachment codes: a length-ten binary code of distances 4 or 6.
def K2(d): return ((10-2*d)**2-10)//2
assert K2(4)==K2(6)==-3 and K2(0)//3+1==16
# Norm budgets for 0 through 9 pairs at weight 18.
assert [p for p in range(1,10) if F(19-p,4)<=3]==[7,8,9]
assert 16+5<22
assert 20-14+2<22
# Entirely paired host: the one-low triangle bound forces at least two full masks.
assert 956-24*22-2*(16*15//2)==188
assert 22*8+8<188
# All full masks are adjacent by the nonedge cap and share all 18 highs.
assert 20-18+2==4 and 18+(22-4)>20
out={'pure_max_components':2,'pure_component_mean_test':[str(diag*(same+F(1,4))),str(cross*cross)],
     'half_binary_code_max':16,'full_mask_max_when_seven_or_eight_pairs_and_half_present':5,
     'all_paired_full_masks_min':2,'all_paired_full_masks_max':4}
print(json.dumps(out,indent=2,sort_keys=True))
if len(sys.argv)>1: assert json.loads(Path(sys.argv[1]).read_text())==out
