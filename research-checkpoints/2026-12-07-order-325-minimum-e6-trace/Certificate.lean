import Std

def ratio (m n d : Int) : Prop :=
   ((8*m-182)*325-(m-9)*4*m)*d = (m-14)*975*n

theorem exactTrace : ratio 35 62 45 ∧ ratio 39 578 375 := by
  unfold ratio
  decide

#print axioms ratio
#print axioms exactTrace
