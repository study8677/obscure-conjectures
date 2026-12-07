import Std

def traceRatio (m n k : Int) : Prop :=
    ((11*m - 249)*325 - (m-9)*8*m)*k = 3*325*(m-14)*n

theorem traceValues : traceRatio 35 568 315 ∧ traceRatio 39 252 125 := by
  unfold traceRatio
  decide

#print axioms traceRatio
#print axioms traceValues
