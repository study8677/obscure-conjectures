import AWGNSimplexAdjustedConvexWeights

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates finSum)
open AwgnFieldToolkit (mul_pos mul_le_mul_of_nonneg_right le_of_lt div_mul_cancel)

noncomputable def simplexPerturbWeights {h : Nat}
    (α u : Nat→Fin (h+1)→R) (δ : Nat→Fin h→R) (w : Nat→R) (t : Nat) : Fin (h+1)→R :=
  Fin.cases (α t 0) (fun i=>α t i.succ+δ t i*u t i.succ/w t)

theorem simplex_perturbation_eventually_close {h : Nat}
    (α u : Nat→Fin (h+1)→R) (δ : Nat→Fin h→R) (w : Nat→R)
    (ap : ∀ t i,0<α t i) (wp : ∀ t,0<w t)
    (dl : ∀ i,RealConverges (fun t=>δ t i) 0)
    (sl : ∀ i,RealConverges (fun t=>u t i/(w t*α t i)) 0) :
    (∃ N,∀ t,N≤t→∀ i,3*α t i/4≤simplexPerturbWeights α u δ w t i ∧
      simplexPerturbWeights α u δ w t i≤5*α t i/4) := by
  have close (i : Fin h) : ∃ N,∀ t,N≤t→
      -(1/4:R)≤δ t i*(u t i.succ/(w t*α t i.succ)) ∧
      δ t i*(u t i.succ/(w t*α t i.succ))≤1/4 := by
    have L := limit_mul _ _ _ _ (dl i) (sl i.succ)
    rw [AwgnFieldToolkit.zero_mul] at L
    obtain ⟨N,NL⟩ := L (1/4) (by grind only)
    exact ⟨N,fun t ht=>by have H:=NL t ht;grind only⟩
  obtain ⟨N,HN⟩ := general_finite_common_tail _ close
  refine ⟨N,fun t ht i=>?_⟩
  refine Fin.cases ?_ (fun j=>?_) i
  · change 3*α t 0/4≤α t 0 ∧ α t 0≤5*α t 0/4
    have H := ap t 0
    grind only
  · have P := ap t j.succ
    have W := wp t
    have C := HN t ht j
    have L := mul_le_mul_of_nonneg_right C.1 (le_of_lt P)
    have U := mul_le_mul_of_nonneg_right C.2 (le_of_lt P)
    have H := div_mul_cancel (a:=u t j.succ)
      (show w t*α t j.succ≠0 by have V:=mul_pos W P;grind only)
    have J := div_mul_cancel (a:=δ t j*u t j.succ) (show w t≠0 by grind only)
    have inv := div_mul_cancel (a:=1) (show w t≠0 by grind only)
    have G := congrArg (fun c:R=>c*(1/w t)) H
    have AA : δ t j*(u t j.succ/(w t*α t j.succ))*α t j.succ=δ t j*u t j.succ/w t := by grind only
    rw [AA] at L U
    change 3*α t j.succ/4≤α t j.succ+δ t j*u t j.succ/w t ∧
      α t j.succ+δ t j*u t j.succ/w t≤5*α t j.succ/4
    grind only

theorem simplex_perturbation_coordinates {h d : Nat}
    (A : Fin (h+1)→Fin d→R) (α u : Nat→Fin (h+1)→R)
    (δ : Nat→Fin h→R) (w : Nat→R) (t : Nat) (j : Fin d) :
    coordinates A (simplexPerturbWeights α u δ w t) j =
      coordinates A (α t) j+
        finSum (fun i : Fin h=>δ t i*u t i.succ/w t*A i.succ j) := by
  unfold coordinates
  rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ]
  change α t 0*A 0 j+finSum (fun i : Fin h=>(α t i.succ+δ t i*u t i.succ/w t)*A i.succ j)=_
  have E : (fun i : Fin h=>(α t i.succ+δ t i*u t i.succ/w t)*A i.succ j)=
      (fun i=>α t i.succ*A i.succ j+δ t i*u t i.succ/w t*A i.succ j) := by funext i;grind only
  rw [E,AwgnFieldProjection.finSum_add]
  grind only

theorem simplex_perturbation_mass_limit {h : Nat}
    (α u : Nat→Fin (h+1)→R) (δ : Nat→Fin h→R) (w : Nat→R)
    (am : ∀ t,finSum (α t)=1) (ap : ∀ t i,0<α t i) (wp : ∀ t,0<w t)
    (dl : ∀ i,RealConverges (fun t=>δ t i) 0)
    (sl : ∀ i,RealConverges (fun t=>u t i/(w t*α t i)) 0) :
    RealConverges (fun t=>finSum (simplexPerturbWeights α u δ w t)) 1 :=
  simplex_adjusted_source_mass_limit α (simplexPerturbWeights α u δ w) u δ w am ap wp dl sl (fun _=>rfl) (fun _ _=>rfl)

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
