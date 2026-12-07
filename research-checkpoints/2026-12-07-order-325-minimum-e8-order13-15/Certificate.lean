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

theorem orbitTotal13 : (30240 + 30240 + 362880 + 60480 + 362880 + 181440 + 362880 + 60480 + 362880 + 362880 + 362880 + 725760 + 725760 + 725760 + 725760 + 725760 + 725760 : Nat) = 6894720 := by decide
theorem orbitTotal14 : (15120 + 15120 + 15120 + 181440 + 15120 + 181440 + 103680 + 103680 : Nat) = 630720 := by decide
theorem orbitTotal15 : (1008 + 30240 + 120960 + 2016 + 30240 + 20160 + 241920 + 181440 + 90720 + 90720 + 362880 + 120960 + 725760 + 725760 + 725760 + 725760 + 362880 + 725760 + 20160 + 40320 + 362880 + 181440 + 72576 + 15120 + 725760 + 362880 + 181440 + 60480 + 120960 + 362880 : Nat) = 7791840 := by decide
#print axioms orbitTotal13
#print axioms orbitTotal14
#print axioms orbitTotal15
