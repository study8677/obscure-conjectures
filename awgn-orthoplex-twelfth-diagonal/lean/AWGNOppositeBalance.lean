import AWGNSpanningConvexWeights

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum finSum_succ finSum_zero_size finSum_nonneg)

def oppositeCoeff (a b : R) (i : Fin 2) : R := Fin.cases a (fun _=>b) i

theorem opposite_convex_weights_common_tail
    (h w N : Nat→Fin 2→R) (s : Nat→R) (C : R)
    (hN0 : ∀ t i,0≤N t i) (hs : ∀ t,0≤s t) (hC : 0≤C)
    (p q : R) (hp : 0<p) (hq : q<0)
    (hP : RealConverges (fun t=>w t 0*h t 0) p)
    (hQ : RealConverges (fun t=>w t 1*h t 1) q)
    (nv : Fin 2→R) (hv : ∀ i,RealConverges (fun t=>w t i*N t i) (nv i))
    (hv0 : ∀ i,0<nv i) (hnsmall : ∀ i,RealConverges (fun t=>s t*N t i) 0) :
    ∃ J : Nat, ∃ α : Nat→Fin 2→R, ∃ L : Nat→R,
      (∀ t i,0≤α t i) ∧ (∀ t,finSum (α t)=1) ∧ (∀ t,0≤L t) ∧
      (∀ t i,N (t+J) i≤L t*α t i) ∧
      (∀ t,finSum (fun i=>α t i*h (t+J) i)=0) ∧
      RealConverges (fun t=>(2*C*finSum (fun i=>α t i*N (t+J) i))*s (t+J)*s (t+J)*L t) 0 := by
  let a := fun t=>w t 0*h t 0
  let b := fun t=>w t 1*h t 1
  let d := fun t=>oppositeCoeff (-b t) (a t)
  let d0 := oppositeCoeff (-q) p
  have D (i : Fin 2) : i=0 ∨ i=1 := by omega
  have dlim i : RealConverges (fun t=>d t i) (d0 i) := by
    rcases D i with E|E <;> subst i
    · exact limit_neg _ _ hQ
    · exact hP
  have dq i : 0<d0 i := by
    rcases D i with E|E <;> subst i
    · change 0< -q
      grind
    · exact hp
  let raw := fun t i=>d t i*w t i
  obtain ⟨ell,up,ell0,_,J,H⟩ := positive_sequence_family_boxes
    (fun t i=>raw t i*N t i) (fun i=>d0 i*nv i)
    (fun i=>by
      have E := limit_mul _ _ _ _ (dlim i) (hv i)
      have eq : (fun t=>raw t i*N t i)=(fun t=>d t i*(w t i*N t i)) := by
        funext t
        dsimp [raw]
        grind
      rwa [eq])
    (fun i=>AwgnFieldToolkit.mul_pos (dq i) (hv0 i))
  let α := fun t=>normalizedWeights (raw (t+J))
  let z := fun t=>ell/finSum (raw (t+J))
  let L := fun t=>balancedMajorizer (N (t+J)) (z t)
  have raw0 t i : 0<raw (t+J) i := by
    have Q := (H (t+J) (by omega) i).1
    by_cases E : 0<raw (t+J) i
    · exact E
    · have G := AwgnFieldToolkit.mul_nonneg (show 0≤ -raw (t+J) i by grind) (hN0 (t+J) i)
      grind
  have mass0 t : 0<finSum (raw (t+J)) := positive_weight_mass _ (by decide) (raw0 t)
  have hα t i : 0≤α t i := by
    have Rr := AwgnFieldToolkit.mul_pos (raw0 t i) (inverse_positive_of_positive _ (mass0 t))
    change 0≤raw (t+J) i/finSum (raw (t+J))
    grind
  have hmass t : finSum (α t)=1 := normalized_weights_mass_one _ (mass0 t)
  have bounds t : 0<z t ∧ ∀ i,z t≤α t i*N (t+J) i ∧ α t i*N (t+J) i≤(up/ell)*z t :=
    normalized_weights_ratio_bounds (raw (t+J)) (N (t+J)) ell up (mass0 t) ell0
      (fun i=>H _ (by omega) i)
  have L0 t : 0≤L t :=
    le_div_of_mul_le 0 _ _ (bounds t).1 (by
      have G := finSum_nonneg (fun i=>N (t+J) i*N (t+J) i)
        (fun i=>AwgnFieldToolkit.mul_nonneg (hN0 _ i) (hN0 _ i))
      grind)
  have B t i : N (t+J) i≤L t*α t i :=
    balanced_majorizer_controls _ _ _ (bounds t).1 (hN0 _) (hα t) (fun i=>(bounds t).2 i |>.1) i
  have lbudget := reciprocal_balance_coefficient_tends_zero
    (fun t=>N (t+J)) α z (fun t=>s (t+J)) C (up/ell) (fun t=>(bounds t).1) hC
    (fun t=>hs _) (fun t=>hN0 _) hα (fun i=>convergence_after_common_tail _ _ (hnsmall i) J)
    (fun t i=>(bounds t).2 i |>.2)
  refine ⟨J,α,L,hα,hmass,L0,B,?_,lbudget⟩
  intro t
  rw [finSum_succ,finSum_succ,finSum_zero_size]
  have E : (raw (t+J) 0/finSum (raw (t+J)))*finSum (raw (t+J))=raw (t+J) 0 :=
    AwgnFieldToolkit.div_mul_cancel (by have H:=mass0 t;grind)
  have F : (raw (t+J) 1/finSum (raw (t+J)))*finSum (raw (t+J))=raw (t+J) 1 :=
    AwgnFieldToolkit.div_mul_cancel (by have H:=mass0 t;grind)
  have Q : raw (t+J) 0*h (t+J) 0+raw (t+J) 1*h (t+J) 1=0 := by
    change (-b (t+J)*w (t+J) 0)*h (t+J) 0+(a (t+J)*w (t+J) 1)*h (t+J) 1=0
    dsimp [a,b]
    grind
  have M := mass0 t
  change (raw (t+J) 0/finSum (raw (t+J)))*h (t+J) 0+
     ((raw (t+J) 1/finSum (raw (t+J)))*h (t+J) 1+0)=0
  grind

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
