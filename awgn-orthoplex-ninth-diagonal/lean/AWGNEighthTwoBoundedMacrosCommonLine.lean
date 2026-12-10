import AWGNEighthBoundedMergePolarClique

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent)

set_option maxHeartbeats 2300000 in
/-- Only one macro may have a transverse component. All other projected
limits being on the same line still gives the full one-dimensional
edge count, because compression preserves any dot product with a line vector. -/
theorem two_bounded_macros_one_transverse_line_clique {h k : Nat}
    (E : Fin h→Fin (h+1)→R) (ei : CoordinateIndependent E)
    (U V P Q : Nat→Fin (h+1)→R) (F : Nat→Fin k→Fin (h+1)→R)
    (x y : Fin (h+1)→R) (f : Fin k→Fin (h+1)→R) (K : R)
    (xL : ∀ j,RealConverges (fun t=>P t j) (x j))
    (yL : ∀ j,RealConverges (fun t=>Q t j) (y j))
    (fL : ∀ i j,RealConverges (fun t=>F t i j) (f i j))
    (yn : ∀ j,dot (E j) y=0) (fn : ∀ i j,dot (E j) (f i)=0)
    (UV : RelativeScoreTail (fun t=>dot (U t) (V t)) (fun t=>dot (P t) (Q t)) K)
    (UF : ∀ i,RelativeScoreTail (fun t=>dot (U t) (F t i)) (fun t=>dot (P t) (F t i)) K)
    (VF : ∀ i,RelativeScoreTail (fun t=>dot (V t) (F t i)) (fun t=>dot (Q t) (F t i)) K) :
    HasTargetDotEdges (k+1) (fun t=>Fin.cases (U t) (Fin.cases (V t) (F t))) := by
  let A : Nat→Fin (k+2)→Fin (h+1)→R := fun t=>Fin.cases (U t) (Fin.cases (V t) (F t))
  let b : Fin (k+1)→Fin (h+1)→R := Fin.cases y f
  let a : Fin (k+2)→Fin (h+1)→R := Fin.cases x b
  have bn i : ∀ j,dot (E j) (b i)=0 := Fin.cases yn fn i
  obtain ⟨D,pres,_⟩ := fixed_normal_subspace_dot_compression E ei
  have fUV := relative_score_tail_limit UV (limit_dot _ _ _ _ xL yL)
  have fUF i := relative_score_tail_limit (UF i) (limit_dot _ _ _ _ xL (fL i))
  have fVF i := relative_score_tail_limit (VF i) (limit_dot _ _ _ _ yL (fL i))
  have dl (i j : Fin (k+2)) : i≠j→RealConverges (fun t=>dot (A t i) (A t j)) (dot (a i) (a j)) := by
    refine Fin.cases ?_ (fun i=>Fin.cases ?_ (fun i=>?_) i) i
    · refine Fin.cases (fun H=>False.elim (H rfl)) (fun j=>Fin.cases (fun _=>fUV) (fun j _=>fUF j) j) j
    · refine Fin.cases ?_ (fun j=>Fin.cases (fun H=>False.elim (H rfl)) (fun j _=>fVF j) j) j
      intro _
      simpa only [A,a,b,Fin.cases_zero,Fin.cases_succ,dot_comm (V _) (U _),dot_comm y x] using fUV
    · refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun j _=>limit_dot _ _ _ _ (fL i) (fL j)) j) j
      · intro _
        simpa only [A,a,b,Fin.cases_zero,Fin.cases_succ,dot_comm (F _ i) (U _),dot_comm (f i) x] using fUF i
      · intro _
        simpa only [A,a,b,Fin.cases_zero,Fin.cases_succ,dot_comm (F _ i) (V _),dot_comm (f i) y] using fVF i
  have dom (i j : Fin (k+2)) : i≠j→dot (D (a i)) (D (a j))≤dot (a i) (a j) := by
    refine Fin.cases ?_ (fun i=>?_) i
    · refine Fin.cases (fun H=>False.elim (H rfl)) (fun j _=>?_) j
      change dot (D x) (D (b j))≤dot x (b j)
      rw [dot_comm (D x),pres _ _ (bn j),dot_comm (b j)]
      exact AwgnFieldToolkit.le_refl
    · intro _
      change dot (D (b i)) (D (a j))≤dot (b i) (a j)
      rw [pres _ _ (bn i)]
      exact AwgnFieldToolkit.le_refl
  have H := target_dot_edges_of_compression A (fun i=>D (a i)) (fun e=>dot (a e.1) (a e.2)) dl dom
  rwa [show k+2-1=k+1 by omega] at H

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
