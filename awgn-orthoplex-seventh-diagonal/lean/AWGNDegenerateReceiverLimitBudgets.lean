import AWGNDegeneratePhysicalNegativeBudget
import AWGNFourRayLimitBudgets

namespace AwgnCompletion
local notation "R" => RatCompletion

theorem bounded_factor_times_vanishing (a b : Nat→R) (M : R)
    (ha : RealConverges a 0) (hB : ∃ N,∀ t,N≤t→realAbs (b t)≤M) :
    RealConverges (fun t=>a t*b t) 0 := by
  intro ε he
  obtain ⟨J,HJ⟩ := hB
  let Rr := realAbs M+1
  have rpos : 0<Rr := by have T:=(realAbs_bounds M).1;dsimp [Rr];grind
  have pos := AwgnFieldToolkit.mul_pos he (inverse_positive_of_positive _ rpos)
  obtain ⟨N,H⟩ := ha (ε/Rr) (by grind)
  have m := AwgnFieldToolkit.div_mul_cancel (a:=ε) (show Rr≠0 by grind)
  refine ⟨N+J,fun t ht=>?_⟩
  have A := H t (by omega)
  have B := HJ t (by omega)
  have C := realAbs_bounds (b t)
  have Hm := realAbs_bounds M
  have B2 : -Rr≤b t ∧ b t≤Rr := by dsimp [Rr];constructor <;> grind
  have G := real_mul_cap (a t) (b t) (ε/Rr) Rr (by constructor <;> grind) B2
  have narrow : realAbs (a t) < ε/Rr := by
    unfold realAbs
    split <;> grind
  have Nw := AwgnFieldToolkit.mul_pos rpos (show 0<ε/Rr-realAbs (a t) by grind)
  have LA := abs_product_of_caps (a t) (b t) (realAbs (a t)) Rr AwgnFieldToolkit.le_refl
    (multiscale_abs_of_box _ _ B2)
  have Jj := realAbs_bounds (a t*b t)
  constructor <;> grind

theorem cross_receiver_envelope_of_bounded_deficit (a b r f E : Nat→R) (K : R)
    (ha : RealConverges a 0) (hb : RealConverges b 0)
    (hr : RealConverges r 0) (hf : RealConverges f 0)
    (hE : ∃ N,∀ t,N≤t→realAbs (E t)≤K) :
    RealConverges (fun t=>crossReceiverEnvelope (a t) (b t) (r t) (f t) (E t)) 0 := by
  have G := limit_add _ _ _ _ (limit_const (1:R)) ha
  have A := limit_mul _ _ _ _ G hb
  rw [AwgnFieldToolkit.mul_zero] at A
  have AB := bounded_factor_times_vanishing _ _ K A hE
  have B := limit_mul _ _ _ _ hr hf
  have C := limit_add _ _ _ _ AB B
  have D := limit_add _ _ _ _ (limit_mul _ _ _ _ (limit_const (2:R)) C) hf
  have Z : (2:R)*(0+0*0)+0=0 := by grind
  rwa [Z] at D

theorem degenerate_negative_multiplier_vanishes
    (P s LA n : Nat→R) (c L : R)
    (ha : RealConverges (fun t=>P t*s t*s t*LA t) 0)
    (hn : RealConverges (fun t=>s t*n t) 0) :
    RealConverges (fun t=>((1+c)*P t*s t*s t*LA t)+
       ((2*(s t+P t*s t*s t*s t*LA t))*(2*(n t*n t))+L*(2*(n t*n t))*s t)*s t) 0 := by
  have A := limit_mul _ _ _ _ (limit_const (1+c)) ha
  have N := limit_mul _ _ _ _ hn hn
  have B := limit_add _ _ _ _
    (limit_mul _ _ _ _ (limit_const (4:R)) (limit_add _ _ _ _ (limit_const (1:R)) ha))
    (limit_const (2*L))
  have H := limit_add _ _ _ _ A (limit_mul _ _ _ _ B N)
  have eq : (fun t=> (1+c)*(P t*s t*s t*LA t)+
      (4*(1+P t*s t*s t*LA t)+2*L)*((s t*n t)*(s t*n t)))=
      (fun t=>((1+c)*P t*s t*s t*LA t)+
       ((2*(s t+P t*s t*s t*s t*LA t))*(2*(n t*n t))+L*(2*(n t*n t))*s t)*s t) := by
    funext t
    grind
  rw [eq,show (1+c)*0+(4*(1+0)+2*L)*(0*0)=0 by grind] at H
  exact H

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
