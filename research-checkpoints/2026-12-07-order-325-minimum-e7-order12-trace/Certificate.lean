import Std

def ratio (m l n d : Int) : Prop :=
  ((l-78)*325 - (m-9)*3*m)*d = 650*(m-14)*n

theorem traceValues : ratio 35 165 131 70 ∧ ratio 39 201 561 250 := by
  unfold ratio
  decide

#print axioms ratio
#print axioms traceValues
