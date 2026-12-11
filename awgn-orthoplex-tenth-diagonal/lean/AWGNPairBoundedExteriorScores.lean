import AWGNBoundedMacroTwoPolars
import AWGNPhysicalOppositePairSetup

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm)

/-- A bounded balanced pair plus all finite exterior blocks forms a
nonnegative limiting clique when two independent nonacute exterior
polars constrain the common normal plane. -/
theorem bounded_pair_two_polar_all_scores {n k : Nat}
    (U P : Nat→Fin (n+3)→R) (F : Nat→Fin k→Fin (n+3)→R)
    (A B : Nat→Fin (n+3)→R) (a b η : Nat→R) (K : R)
    (x e p q : Fin (n+3)→R) (z : Fin k→Fin (n+3)→R)
    (eh : ∀ i : Fin n,e (Fin.castAdd 3 i)=0) (ep : 0<dot e e)
    (xh : InCommonNormalPlane e x) (ph : InCommonNormalPlane e p)
    (qh : InCommonNormalPlane e q) (pp : 0<dot p p)
    (zh : ∀ i,InCommonNormalPlane e (z i))
    (pq : dot p q≤0) (det : 0<dot p p*dot q q-dot p q*dot p q)
    (al : RealConverges a 0) (bl : RealConverges b 0)
    (a0 : ∀ t,0≤a t) (b0 : ∀ t,0≤b t)
    (pL : ∀ j,RealConverges (fun t=>a t*A t j) (p j))
    (qL : ∀ j,RealConverges (fun t=>b t*B t j) (q j))
    (xL : ∀ j,RealConverges (fun t=>P t j) (x j))
    (fL : ∀ i j,RealConverges (fun t=>F t i j) (z i j))
    (ηl : RealConverges η 0) (η0 : ∀ t,0≤η t)
    (APS : ∀ t,dot (U t) (A t)≤K) (BPS : ∀ t,dot (U t) (B t)≤K)
    (AFS : ∀ t i,dot (A t) (F t i)≤K) (BFS : ∀ t i,dot (B t) (F t i)≤K)
    (AE : ∀ t,realAbs (dot (U t) (A t)-dot (P t) (A t))≤η t*(K-dot (U t) (A t)))
    (BE : ∀ t,realAbs (dot (U t) (B t)-dot (P t) (B t))≤η t*(K-dot (U t) (B t)))
    (FS : ∀ t i,dot (U t) (F t i)≤K)
    (FE : ∀ t i,realAbs (dot (U t) (F t i)-dot (P t) (F t i))≤η t*(K-dot (U t) (F t i))) :
    let M : Nat→Fin (k+1)→Fin (n+3)→R := fun t=>Fin.cases (U t) (F t)
    let C : Fin (k+1)→Fin (n+3)→R := Fin.cases x z
    (∀ i j : Fin (k+1),0≤dot (C i) (C j)) ∧
    (∀ i j : Fin (k+1),i≠j→RealConverges (fun t=>dot (M t i) (M t j)) (dot (C i) (C j))) := by
  intro M C
  have pc : dot p x≤0 := by
    rw [dot_comm]
    exact compact_polar_from_relative_scores U P A (fun _=>1) a η K 1 0 x p
      (limit_const 1) al (by grind only) (fun _=>by grind only) a0 ηl
      (fun j=>by simpa only [Lean.Grind.Semiring.one_mul] using xL j) pL APS AE
  have qc : dot q x≤0 := by
    rw [dot_comm]
    exact compact_polar_from_relative_scores U P B (fun _=>1) b η K 1 0 x q
      (limit_const 1) bl (by grind only) (fun _=>by grind only) b0 ηl
      (fun j=>by simpa only [Lean.Grind.Semiring.one_mul] using xL j) qL BPS BE
  have pz i : dot p (z i)≤0 :=
    projected_polar_from_diverging_anchor A (fun t=>F t i) a p (z i) K a0 al pL (fL i) (fun t=>AFS t i)
  have qz i : dot q (z i)≤0 :=
    projected_polar_from_diverging_anchor B (fun t=>F t i) b q (z i) K b0 bl qL (fL i) (fun t=>BFS t i)
  refine ⟨common_plane_independent_polar_products e p q C eh ep ph qh pp
    (fun i=>Fin.cases xh zh i) (fun i=>Fin.cases pc pz i) (fun i=>Fin.cases qc qz i) pq det,?_⟩
  have cross i : RealConverges (fun t=>dot (U t) (F t i)) (dot x (z i)) :=
    raw_score_limit_of_projected K _ ηl (limit_const 0) η0 (fun _=>AwgnFieldToolkit.le_refl)
      (fun t=>FS t i) (limit_dot _ _ _ _ xL (fL i)) (fun t=>by rw [AwgnFieldToolkit.add_zero];exact FE t i)
  intro i j
  refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j
  · intro H
    exact False.elim (H rfl)
  · intro _
    exact cross j
  · intro _
    simpa only [M,C,Fin.cases_succ,Fin.cases_zero,dot_comm (F _ _),dot_comm (z i) x] using cross i
  · intro _
    exact limit_dot _ _ _ _ (fL i) (fL j)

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
