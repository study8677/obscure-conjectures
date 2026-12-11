import AWGNCrossReceiverNormalized
import AWGNWeightedNormalLineLimit

namespace AwgnCompletion
local notation "R" => RatCompletion

def crossReceiverEnvelope (a b r f E : R) : R :=
  2*((1+a)*b*E+r*f)+f

theorem cross_receiver_envelope_nonnegative (a b r f E : R)
    (ha : 0≤a) (hb : 0≤b) (hr : 0≤r) (hf : 0≤f) (hE : 0≤E) :
    0≤crossReceiverEnvelope a b r f E := by
  have H := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg (show 0≤1+a by grind) hb) hE
  have J := AwgnFieldToolkit.mul_nonneg hr hf
  have G := AwgnFieldToolkit.mul_nonneg (show 0≤(2:R) by grind) (show 0≤(1+a)*b*E+r*f by grind)
  unfold crossReceiverEnvelope
  grind

theorem cross_receiver_envelope_vanishes (a b r f E : Nat→R) (K : R)
    (ha : RealConverges a 0) (hb : RealConverges b 0)
    (hr : RealConverges r 0) (hf : RealConverges f 0)
    (hE : RealConverges E K) :
    RealConverges (fun t=>crossReceiverEnvelope (a t) (b t) (r t) (f t) (E t)) 0 := by
  have G := limit_add _ _ _ _ (limit_const (1:R)) ha
  have A := limit_mul _ _ _ _ (limit_mul _ _ _ _ G hb) hE
  have B := limit_mul _ _ _ _ hr hf
  have C := limit_add _ _ _ _ A B
  have D := limit_add _ _ _ _ (limit_mul _ _ _ _ (limit_const (2:R)) C) hf
  have Z : (2:R)*((1+0)*0*K+0*0)+0=0 := by grind
  rw [Z] at D
  exact D

theorem weighted_cross_projection_uniform_abs (U W a B E v : Nat→R) (K : R)
    (hv : ∀ t,0≤v t ∧ v t≤1)
    (hU : ∀ t,U t≤K) (hE : ∀ t,v t*(K-U t)≤E t)
    (ha : RealConverges a 0) (hB : RealConverges B 0) (hEL : RealConverges E K)
    (err : ∀ t,realAbs (v t*(U t-W t))≤a t*E t+B t) :
    ∃ M:R,∃ N,∀ t,N≤t→realAbs (v t*W t)≤M := by
  let Z := fun t=>realAbs K+E t+a t*E t+B t
  have hZ : RealConverges Z (realAbs K+K) := by
    have G := limit_add _ _ _ _
      (limit_add _ _ _ _ (limit_add _ _ _ _ (limit_const (realAbs K)) hEL)
        (limit_mul _ _ _ _ ha hEL)) hB
    have H : realAbs K+K+0*K+0=realAbs K+K := by grind
    rwa [H] at G
  obtain ⟨N,H⟩ := hZ 1 (by grind)
  refine ⟨realAbs K+K+1,N,fun t ht=>?_⟩
  have C := normalized_receiver_weighted_transfer (U t) (W t) K (a t) (B t) (E t) (v t)
    (hv t).1 (hv t).2 (hU t) (hE t) (err t)
  have P := (H t ht).1
  change realAbs (v t*W t)≤Z t at C
  grind

theorem finite_receiver_actual_vanishes (U W a B J : Nat→R) (K j : R)
    (haL : RealConverges a 0) (hBL : RealConverges B 0) (hJL : RealConverges J j)
    (ha0 : ∀ t,0≤a t) (hB0 : ∀ t,0≤B t) (hJ0 : ∀ t,0≤J t)
    (hU : ∀ t,U t≤K) (hW : RealConverges W 0)
    (err : ∀ t,realAbs (U t-W t)≤a t*(K-U t)+J t*B t) :
    RealConverges U 0 := by
  have Bv := limit_mul _ _ _ _ hJL hBL
  rw [AwgnFieldToolkit.mul_zero] at Bv
  obtain ⟨N,H⟩ := hW 1 (by grind)
  have L := vanishing_projection_error_from_bounded_projected K (-1) haL Bv ha0
    (fun t=>AwgnFieldToolkit.mul_nonneg (hJ0 t) (hB0 t)) hU
    ⟨N,fun t ht=>by have W:=(H t ht).2;grind⟩ err
  have G := limit_add _ _ _ _ L hW
  have E : (fun t=>(U t-W t)+W t)=U := by
    funext t;grind
  rwa [E,AwgnFieldToolkit.zero_add] at G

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
