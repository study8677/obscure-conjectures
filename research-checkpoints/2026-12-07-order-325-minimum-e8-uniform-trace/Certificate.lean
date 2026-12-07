import Std

def traceRatio (m d n k : Int) : Prop :=
  ((4*m - d - 72)*325 - (m-9)*2*m)*k = 325*(m-14)*n

theorem deficit10 (b c : Nat) (hb : b ≤ 8) (hc : c ≤ 1) :
    b+2*c ≤ 10 := by omega

theorem deficit2 (c : Nat) (hc : c ≤ 1) : 2*c ≤ 2 := by omega

theorem trace_values :
    traceRatio 35 10 262 105 ∧ traceRatio 35 2 302 105 ∧
    traceRatio 39 10 334 125 ∧ traceRatio 39 2 374 125 := by
  unfold traceRatio
  decide

#print axioms traceRatio
#print axioms deficit10
#print axioms deficit2
#print axioms trace_values

theorem evenCases (m : Nat) (lo : 8 ≤ m) (hi : m ≤ 24) (even : m % 2=0) :
    m=8 ∨ m=10 ∨ m=12 ∨ m=14 ∨ m=16 ∨ m=18 ∨ m=20 ∨ m=22 ∨ m=24 := by omega

#print axioms evenCases
