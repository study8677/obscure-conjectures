import Std

def result (m d lo n k : Int) : Prop :=
  lo = 11*(m-12) - 2*d/3 ∧
  ((216+lo-396)*325 - (m-9)*9*m)*k = 4*325*(m-14)*n

theorem traceValues : result 35 3 251 229 420 ∧ result 39 6 293 403 500 := by
  unfold result
  decide

#print axioms result
#print axioms traceValues
