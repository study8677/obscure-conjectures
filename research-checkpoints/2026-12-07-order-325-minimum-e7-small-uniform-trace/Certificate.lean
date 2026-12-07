import Std

def traceRatio (m h l n d : Int) : Prop :=
    ((4*h+l-126)*325-(m-9)*3*m)*d=650*(m-14)*n

theorem traceValues :
    traceRatio 35 9 171 121 70 ∧ traceRatio 39 9 207 531 250 ∧
    traceRatio 35 11 167 383 210 ∧ traceRatio 39 11 203 551 250 := by
  unfold traceRatio
  decide

#print axioms traceRatio
#print axioms traceValues
