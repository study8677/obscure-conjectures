import Std

theorem affineLower (ma a b k : Int) :
    ma+2*k+9*b+7*(k-a) = 9*(a+b+k)+ma-16*a := by omega

def traceRatio (m n d : Int) : Prop :=
    ((m-16)*325-(m-9)*m)*d=(m-14)*325*n

theorem values : traceRatio 35 27 35 ∧ traceRatio 39 97 125 := by
  unfold traceRatio
  decide

#print axioms affineLower
#print axioms traceRatio
#print axioms values
