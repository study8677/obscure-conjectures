import AWGNTwoPolarSupportsFive
import AWGNEighthRegularSpanningSelector

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg)

theorem full_polar_finite_dot_nonnegative {h d : Nat}
    (Head : Fin h→Fin (h+d)→R) (HI : CoordinateIndependent Head)
    (D : Fin d→Fin (h+d)→R) (DI : CoordinateIndependent D)
    (Dn : ∀ j a,dot (Head j) (D a)=0)
    (off : ∀ i j,i≠j→dot (D i) (D j)≤0)
    (x y : Fin (h+d)→R)
    (xn : ∀ j,dot (Head j) x=0)
    (xp : ∀ a,dot (D a) x≤0) (yp : ∀ a,dot (D a) y≤0) :
    0≤dot x y := by
  obtain ⟨c,c0,xe,_⟩ := ambient_full_polar_negative_cone Head HI D DI Dn off x xn xp
  rw [xe]
  exact negative_frame_nonnegative_dot D c c0 y yp

theorem full_polar_finite_relative_scores {h d f : Nat}
    (Head : Fin h→Fin (h+d)→R) (HI : CoordinateIndependent Head)
    (D : Fin d→Fin (h+d)→R) (DI : CoordinateIndependent D)
    (Dn : ∀ j a,dot (Head j) (D a)=0)
    (off : ∀ i j,i≠j→dot (D i) (D j)≤0)
    (U P : Nat→Fin f→Fin (h+d)→R) (x : Fin f→Fin (h+d)→R) (K : R)
    (xn : ∀ i j,dot (Head j) (x i)=0) (xp : ∀ i a,dot (D a) (x i)≤0)
    (xL : ∀ i j,RealConverges (fun t=>P t i j) (x i j))
    (rel : ∀ i j,i≠j→RelativeScoreTail (fun t=>dot (U t i) (U t j)) (fun t=>dot (P t i) (P t j)) K) :
    HasTargetDotEdges f U := by
  let pairs := withinList (List.finRange f)
  have ne e (em : e∈pairs) : e.1≠e.2 := (within_pair_mem _ e em).2.2 (List.nodup_finRange _)
  let r : Fin f×Fin f→R := fun e=>dot (x e.1) (x e.2)
  have lim e (em : e∈pairs) : RealConverges (fun t=>dot (U t e.1) (U t e.2)) (r e) :=
    relative_score_tail_limit (rel _ _ (ne e em)) (limit_dot _ _ _ _ (xL e.1) (xL e.2))
  have nonneg : 0≤realListSum pairs r := PlanarAux.planar_fold_nonneg pairs _ (fun e _=>
    full_polar_finite_dot_nonnegative Head HI D DI Dn off _ _ (xn _) (xp _) (xp _))
  have count : f*(f-1)≤2*pairs.length := by
    have E := within_list_count (List.finRange f)
    rw [List.length_finRange] at E
    change f*(f-1)≤2*(withinList (List.finRange f)).length
    simpa only [Nat.mul_sub,Nat.mul_one] using (show f*f-f≤2*(withinList (List.finRange f)).length by omega)
  exact ⟨pairs,count,within_oriented_unique (List.finRange f) (List.nodup_finRange _),ne,r,lim,nonneg⟩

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
