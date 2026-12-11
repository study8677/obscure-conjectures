import AWGNRankOneRelativeError
import AWGNPhysicalTransverseBound

namespace AwgnCompletion
local notation "R" => RatCompletion

def DivergesPositively (s : Nat→R) : Prop := ∀ M:R, ∃ N,∀ t,N≤t→M<s t

theorem inverse_positive_of_positive (x : R) (h : 0<x) : 0<1/x := by
  have E : (1/x)*x=1 := AwgnFieldToolkit.div_mul_cancel (by grind)
  by_cases H : 0<1/x
  · exact H
  · have F := AwgnFieldToolkit.mul_le_mul_of_nonneg_right (show 1/x≤0 by grind)
      (AwgnFieldToolkit.le_of_lt h)
    rw [E,AwgnFieldToolkit.zero_mul] at F
    grind

theorem inverse_diverging_scale_vanishes (s : Nat→R) (hs : ∀ t,0<s t)
    (h : DivergesPositively s) : RealConverges (fun t=>1/s t) 0 := by
  intro ε hε
  obtain ⟨N,H⟩ := h (1/ε)
  refine ⟨N,fun t ht=>?_⟩
  have E : (1/(s t))*(s t)=1 := AwgnFieldToolkit.div_mul_cancel (by have J:=hs t;grind)
  have E' : (1/ε)*ε=1 := AwgnFieldToolkit.div_mul_cancel (by grind)
  have J := AwgnFieldToolkit.mul_pos hε (show 0<s t-1/ε by have X:=H t ht;grind)
  have hp := inverse_positive_of_positive _ (hs t)
  have cap : 1/s t<ε := by
    by_cases h : 1/s t<ε
    · exact h
    · have T := AwgnFieldToolkit.mul_le_mul_of_nonneg_right (show ε≤1/s t by grind)
        (AwgnFieldToolkit.le_of_lt (hs t))
      rw [E] at T
      grind
  exact ⟨by dsimp only;grind,by dsimp only;grind⟩

theorem uniform_rank_one_error_remainders {d : Nat} (s e A : Nat→R) (Q v : R)
    (hs : ∀ t,0<s t) (hd : DivergesPositively s)
    (he : RealConverges e 0) (hA : RealConverges A 0) :
    RealConverges (fun t=>(d:R)*e t*e t/v) 0 ∧
    RealConverges (fun t=>(d:R)*(e t*Q*A t+Q*Q/s t)) 0 := by
  have ss := inverse_diverging_scale_vanishes s hs hd
  have es := limit_mul _ _ _ _ he he
  rw [AwgnFieldToolkit.mul_zero] at es
  have es' := limit_mul _ _ _ _ (limit_const ((d:R)/v)) es
  rw [AwgnFieldToolkit.mul_zero] at es'
  have q1 := limit_mul _ _ _ _ he (limit_const Q)
  rw [AwgnFieldToolkit.zero_mul] at q1
  have q2 := limit_mul _ _ _ _ q1 hA
  rw [AwgnFieldToolkit.mul_zero] at q2
  have q3 := limit_mul _ _ _ _ (limit_const (Q*Q)) ss
  rw [AwgnFieldToolkit.mul_zero] at q3
  have q4 := limit_add _ _ _ _ q2 q3
  rw [show (0:R)+0=0 by grind] at q4
  have q5 := limit_mul _ _ _ _ (limit_const (d:R)) q4
  rw [AwgnFieldToolkit.mul_zero] at q5
  have E1 : (fun t=>(d:R)*e t*e t/v)=(fun t=>((d:R)/v)*(e t*e t)) := by funext t;grind
  have E2 : (fun t=>(d:R)*(e t*Q*A t+Q*Q/s t))=
      (fun t=>(d:R)*(e t*Q*A t+(Q*Q)*(1/s t))) := by funext t;grind
  rw [E1,E2]
  exact ⟨es',q5⟩

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
