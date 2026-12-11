import AWGNFiniteExteriorMergeCharge

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot finSum CoordinateIndependent)
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left le_trans)

theorem vanishing_projection_coefficient_charge {n d : Nat}
    (W : Nat→Fin n→Fin d→R) (Q : Nat→Fin d→R)
    (hW : ∀ t,CoordinateIndependent (W t)) (s : Nat→R) (N : Nat→Fin n→R)
    (s0 : ∀ t,0≤s t) (N0 : ∀ t i,0≤N t i)
    (small : ∀ i,RealConverges (fun t=>s t*N t i) 0)
    (cL : ∀ i,RealConverges (fun t=>projectionCoefficients (W t) (hW t) (Q t) i) 0) :
    let D := fun t=>finSum (fun j=>(s t*N t j)*realAbs (projectionCoefficients (W t) (hW t) (Q t) j))
    (∀ t,0≤D t) ∧ RealConverges D 0 := by
  intro D
  have non t i := mul_nonneg (mul_nonneg (s0 t) (N0 t i))
    (realAbs_bounds (projectionCoefficients (W t) (hW t) (Q t) i)).1
  refine ⟨fun t=>AwgnFieldProjection.finSum_nonneg _ (non t),?_⟩
  have H := limit_finSum (fun t j=>(s t*N t j)*realAbs (projectionCoefficients (W t) (hW t) (Q t) j))
    (fun _=>(0:R)*0) (fun i=>limit_mul _ _ _ _ (small i) (realAbs_limit_zero _ (cL i)))
  simpa only [AwgnFieldToolkit.zero_mul,AwgnFieldProjection.finSum_zero] using H

theorem finite_owner_small_receiver_projection {n d : Nat}
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R) (Q : Nat→Fin d→R)
    (hW : ∀ t,CoordinateIndependent (W t)) (h0 : CoordinateIndependent W0)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (QL : ∀ j,RealConverges (fun t=>Q t j) 0)
    (s : Nat→R) (N : Nat→Fin n→R) (H : R)
    (s0 : ∀ t,0≤s t) (H0 : 0≤H) (N0 : ∀ t i,0≤N t i)
    (small : ∀ i,RealConverges (fun t=>s t*N t i) 0)
    (gram : ∀ t i j,realAbs (axisDefect (W t) i j)≤(H*(s t*s t))*N t i*N t j)
    (i : Fin n) (F : R) (Nf : ∀ t,N t i≤F)
    (b : Nat→R) (B : R) (b0 : ∀ t,0≤b t) (bL : RealConverges b B)
    (bound : ∀ t,realAbs (dot (Q t) (W t i))≤s t*b t) :
    ∃ C : Nat→R,(∀ t,0≤C t) ∧ RealConverges C B ∧
      ∀ t,realAbs (projectionCoefficients (W t) (hW t) (Q t) i)≤s t*C t := by
  have cL := vanishing_input_projection_coefficients W W0 hW h0 WL Q QL
  let D := fun t=>finSum (fun j=>(s t*N t j)*realAbs (projectionCoefficients (W t) (hW t) (Q t) j))
  obtain ⟨D0,DL⟩ := vanishing_projection_coefficient_charge W Q hW s N s0 N0 small cL
  have F0 : 0≤F := le_trans (N0 0 i) (Nf 0)
  let C := fun t=>b t+(H*F)*D t
  refine ⟨C,fun t=>?_,?_,fun t=>?_⟩
  · have H := mul_nonneg (mul_nonneg H0 F0) (D0 t)
    have J := b0 t
    dsimp [C]
    grind only
  · have L := limit_add _ _ _ _ bL (limit_mul _ _ _ _ (limit_const (H*F)) DL)
    simpa only [AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero] using L
  · have G := projection_rhs_plus_weighted_charge (W t) (hW t) (Q t) (N t) H (s t) i (gram t i)
    have J := mul_le_mul_of_nonneg_left (Nf t) (mul_nonneg (mul_nonneg H0 (s0 t)) (D0 t))
    have S := bound t
    change _≤s t*(b t+(H*F)*D t)
    change _≤realAbs (dot (Q t) (W t i))+(H*(s t*N t i))*D t at G
    have B : (H*(s t*N t i))*D t≤s t*((H*F)*D t) := by grind only
    apply le_trans G
    grind only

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
