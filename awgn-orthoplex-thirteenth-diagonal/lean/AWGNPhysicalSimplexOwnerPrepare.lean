import AWGNSimplexDensityRateRoom
import AWGNPhysicalScaledOwnRowCharge
import AWGNSimplexProperTailReferenceTest

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_pos)

set_option maxHeartbeats 2900000 in
/-- An owner-only affine balance of the three heavy sources. No exterior
owner, including the fourth heavy block, is assumed bounded. -/
theorem physical_simplex_owner_prepare {m n d k : Nat}
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (hW : ∀ t,CoordinateIndependent (W t)) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (o : Fin n→CentroidBlock m) (A : Fin (k+1)→CentroidBlock m)
    (Z : Nat→CentroidBlock m→Fin d→R) (good : CentroidBlock m→Prop)
    (og : ∀ i,good (o i)) (ag : ∀ i,good (A i))
    (s : Nat→R) (K H Q S G : R) (s0 : ∀ t,0≤s t) (H0 : 0≤H) (Q0 : 0≤Q) (S0 : 0≤S) (G0 : 0≤G)
    (v : Fin (k+1)→Fin d→R) (l : Fin (k+1)→R)
    (lp : ∀ i,0<l i) (lm : finSum l=1) (lz : coordinates v l=(fun _=>0))
    (aff : ∀ c : Fin (k+1)→R,finSum c=0→coordinates v c=(fun _=>0)→∀ i,c i=0) :
    let N := fun t D=>centroidRawProfile (Z t D)
    let u := fun t i=>compactSiteWeight (fun _ : Fin 1=>Z t (A i)) 0
    (∀ i j,RealConverges (fun t=>u t i*Z t (A i) j) (v i j)) →
    (∀ D,good D→RealConverges (fun t=>s t*N t D) 0) →
    (∀ t i j,realAbs (axisDefect (W t) i j)≤(H*(s t*s t))*N t (o i)*N t (o j)) →
    (∀ t D,good D→∀ j,realAbs (dot (Z t D) (W t j))≤(Q*s t)*N t D*N t (o j)) →
    (∀ t,(H*(s t*s t))*finSum (fun i=>N t (o i)*N t (o i))≤1/2) →
    (∀ t i j,o i≠o j→realAbs (axisDefect (W t) i j)≤(G*(s t*s t))*(K-dot (Z t (o i)) (Z t (o j)))) →
    (∀ t i D,good D→o i≠D→realAbs (dot (W t i) (Z t D))≤(S*s t)*(K-dot (Z t (o i)) (Z t D))) →
    (∀ t D E,good D→good E→D≠E→dot (Z t D) (Z t E)≤K) →
    ∃ J : Nat,∃ r : Nat,∃ p : Fin r→Fin n,∃ ρ : Fin r→Fin (k+1),
      (∀ i,o (p i)=A (ρ i)) ∧ (∀ i,(∃ j,o i=A j)→∃ q,p q=i) ∧
      (∀ i j,p i=p j→i=j) ∧
      ∃ h : ∀ t,CoordinateIndependent (fun i=>W t (p i)),
      ∃ α lam : Nat→Fin (k+1)→R,∃ LA : Nat→R,
        (∀ t i,0<α t i) ∧ (∀ t,finSum (α t)=1) ∧ (∀ t,0≤LA t) ∧
        (∀ t i,N (t+J) (A i)≤LA t*α t i) ∧
        RealConverges (fun t=>s (t+J)*s (t+J)*LA t*finSum (fun i=>α t i*N (t+J) (A i))) 0 ∧
        (∀ t i,0<lam t i) ∧ (∀ i,RealConverges (fun t=>lam t i) (l i)) ∧
        let den := fun t=>finSum (fun i=>lam t i*u (t+J) i)
        (∀ t,0<den t) ∧ (∀ t i,α t i=lam t i*u (t+J) i/den t) ∧
        let Y := fun t i=>orthogonalResidual (fun j=>W t (p j)) (h t) (Z t (A i))
        let P := fun t=>orthogonalResidual (fun j=>W (t+J) (p j)) (h (t+J))
          (coordinates (fun i=>Z (t+J) (A i)) (α t))
        (∀ i j,RealConverges (fun t=>u t i*Y t i j) (v i j)) ∧
        (∀ t (i : Fin k),dot (fun j=>u (t+J) i.succ*Y (t+J) i.succ j) (P t)=0) := by
  intro N u vl shr gc xc sm gs xs cap
  obtain ⟨r,p,ρ,po,pc,pi,hE,_⟩ := physical_source_axis_family_coefficients W hW o A Z s good og
    K H Q S G s0 H0 Q0 S0 G0 gc (fun t i=>xc t (A i) (ag i)) sm gs
    (fun t i j=>xs t j (A i) (ag i))
    (fun t i D Dg _=>xs t i D Dg)
    (fun t i D Dg dis=>cap t _ _ (ag i) Dg (Ne.symm (dis i)))
  have shrO i := shr (o i) (og i)
  have gcr t i j : realAbs (axisDefect (W t) i j)≤H*(s t*N t (o i))*(s t*N t (o j)) := by
    have X := gc t i j
    grind only
  have xcr t D (Dg : good D) j : realAbs (dot (Z t D) (W t j))≤Q*(s t*N t (o j))*N t D := by
    have X := xc t D Dg j
    grind only
  let Y := fun t i=>orthogonalResidual (fun j=>W t (p j)) (hE t) (Z t (A i))
  have up t i : 0<u t i := compact_weight_positive _ _
  have um i : RealConverges (fun t=>u t i*N t (A i)) 1 := by
    have E : (fun t=>u t i*N t (A i))=(fun _=>1) := funext (fun t=>compact_weight_profile_mass _ _)
    rw [E];exact limit_const 1
  have vaL i j : RealConverges (fun t=>u t i*Y t i j) (v i j) :=
    any_owner_subframe_preserves_normalized_limit W W0 p pi hE WL s (fun t j=>N t (o j))
      (fun t=>Z t (A i)) (fun t=>N t (A i)) (fun t=>u t i) H Q (v i) 1 shrO
      (fun t=>le_of_lt (up t i)) (um i) (vl i) gcr (fun t=>xcr t _ (ag i)) j
  let Rm := fun t (i : Fin k) j=>u t i.succ*Y t i.succ j
  obtain ⟨J,U,α,LA,α0,α1,la0,bal,cancel,budget,lam,lamP,LL,dp,de⟩ := partial_span_moving_balance_with_density
    Y Rm u (fun t i=>N t (A i)) s (1/2) up
    (fun _ _=>centroid_raw_profile_nonneg _) s0 (by grind only)
    v (fun i=>v i.succ) vaL (fun i=>vaL i.succ) l lp lm lz (simplex_proper_tail_reference_test v l (lp 0) lz aff)
    (fun _=>1) (fun _=>by grind only) um (fun i=>shr _ (ag i))
  have T t : (t+J)+U=t+(J+U) := Nat.add_assoc ..
  simp only [T] at bal cancel budget dp de
  have ap t i : 0<α t i := by
    rw [de]
    exact (dual_positive_quantities_nonzero _ _ (mul_pos (lamP t i) (up _ i)) (dp t)).2.2.2
  have L : RealConverges (fun t=>s (t+(J+U))*s (t+(J+U))*LA t*finSum (fun i=>α t i*N (t+(J+U)) (A i))) 0 := by
    have E : (fun t=>2*(1/2:R)*finSum (fun i=>α t i*N (t+(J+U)) (A i))*s (t+(J+U))*s (t+(J+U))*LA t)=
        (fun t=>s (t+(J+U))*s (t+(J+U))*LA t*finSum (fun i=>α t i*N (t+(J+U)) (A i))) := by
      funext t;grind only
    rwa [E] at budget
  refine ⟨J+U,r,p,ρ,po,pc,pi,hE,α,lam,LA,ap,α1,la0,bal,L,lamP,LL,dp,de,vaL,?_⟩
  intro t i
  change dot (Rm (t+(J+U)) i)
    (orthogonalResidual (fun j=>W (t+(J+U)) (p j)) (hE (t+(J+U)))
      (coordinates (fun j=>Z (t+(J+U)) (A j)) (α t)))=0
  rw [weighted_projection_residual_commute]
  exact cancel t i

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
