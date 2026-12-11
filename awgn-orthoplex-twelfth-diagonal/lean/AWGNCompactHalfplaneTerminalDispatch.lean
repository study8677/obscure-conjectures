import AWGNCompactPlanePhysicalTerminalRoutes
import AWGNCompactRankOneFamilyRoutes

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)

def finExcept {k : Nat} (a : Fin (k+1)) (i : Fin k) : Fin (k+1) :=
  if h : i.val<a.val then ⟨i.val,by omega⟩ else ⟨i.val+1,by omega⟩

theorem finExcept_avoids {k : Nat} (a : Fin (k+1)) (i : Fin k) : finExcept a i≠a := by
  intro h
  have H := congrArg Fin.val h
  unfold finExcept at H
  split at H <;> simp only at H <;> omega

theorem finExcept_injective {k : Nat} (a : Fin (k+1)) : Function.Injective (finExcept a) := by
  intro i j h
  have H := congrArg Fin.val h
  unfold finExcept at H
  apply Fin.ext
  split at H <;> split at H <;> simp only at H <;> omega

theorem finExcept_covers {k : Nat} (a j : Fin (k+1)) (ne : j≠a) : ∃ i : Fin k,finExcept a i=j := by
  have n : j.val≠a.val := fun e=>ne (Fin.ext e)
  by_cases lt : j.val<a.val
  · let i : Fin k := ⟨j.val,by omega⟩
    exact ⟨i,by unfold finExcept;rw [dite_eq_left lt]⟩
  · let i : Fin k := ⟨j.val-1,by omega⟩
    refine ⟨i,?_⟩
    unfold finExcept
    rw [dite_eq_right (show ¬i.val<a.val by dsimp only [i];omega)]
    apply Fin.ext
    change j.val-1+1=j.val
    omega

/- The first two branches are actual score conclusions. The residual records
exactly why the one-polar and two-independent-polar terminals cannot apply. -/
set_option maxHeartbeats 5500000 in
theorem compact_halfplane_terminal_dispatch {d k : Nat}
    (Raw Pr : Nat→Fin (k+1)→Fin d→R) (s : Nat→Fin (k+1)→R) (u : Fin (k+1)→R)
    (s0 : ∀ t i,0≤s t i) (u0 : ∀ i,0≤u i)
    (L : Fin (k+1)→Fin d→R) (Q : (Fin d→R)→Fin 2→R) (K : R)
    (QP : ∀ i j,dot (Q (L i)) (Q (L j))=dot (L i) (L j))
    (wL : ∀ i,RealConverges (fun t=>s t i) (u i))
    (zL : ∀ i j,RealConverges (fun t=>s t i*Pr t i j) (L i j))
    (rel : ∀ i j,i≠j→RelativeScoreTail (fun t=>dot (Raw t i) (Raw t j)) (fun t=>dot (Pr t i) (Pr t j)) K)
    (p : Fin 2→R) (pp : 0<dot p p) (pol : ∀ i,dot p (Q (L i))≤0) :
    HasTargetDotEdges k Raw ∨
    (∃ b,u b=0 ∧ (∀ i,i≠b→0<u i) ∧
      0<dot p p*dot (Q (L b)) (Q (L b))-dot p (Q (L b))*dot p (Q (L b)) ∧
      HasTargetDotEdges k (fun t i=>Raw t (finExcept b i))) ∨
    (∃ b,u b=0 ∧ (∀ i,i≠b→0<u i) ∧
      dot p p*dot (Q (L b)) (Q (L b))-dot p (Q (L b))*dot p (Q (L b))≤0) ∨
    (∃ a b,a≠b ∧ u a=0 ∧ u b=0) := by
  classical
  by_cases all : ∀ i,0<u i
  · exact Or.inl (compact_plane_one_polar_all_bounded_targets Raw Pr s u all L Q K QP wL zL rel p pp pol)
  have nz : ∃ i,u i=0 := by
    by_cases no : ∃ i,u i=0
    · exact no
    · exact False.elim (all (fun i=>by have H:=u0 i;have N : u i≠0 := fun h=>no ⟨i,h⟩;grind only))
  obtain ⟨b,bz⟩ := nz
  by_cases many : ∃ a,a≠b ∧ u a=0
  · obtain ⟨a,ab,az⟩ := many
    exact Or.inr (Or.inr (Or.inr ⟨a,b,ab,az,bz⟩))
  have others i (ne : i≠b) : 0<u i := by
    have H:=u0 i
    have J : u i≠0 := fun h=>many ⟨i,ne,h⟩
    grind only
  by_cases det : 0<dot p p*dot (Q (L b)) (Q (L b))-dot p (Q (L b))*dot p (Q (L b))
  · refine Or.inr (Or.inl ⟨b,bz,others,det,?_⟩)
    let F := finExcept b
    apply compact_plane_two_independent_polars_bounded_targets (fun t i=>Raw t (F i))
      (fun t i=>Pr t (F i)) (fun t i=>s t (F i)) (fun i=>u (F i)) (fun i=>others _ (finExcept_avoids b i))
      (fun i=>L (F i)) Q K (fun i j=>QP _ _) (fun i=>wL _) (fun i j=>zL _ j)
      (fun i j ne=>rel _ _ (fun h=>ne (finExcept_injective b h))) p (Q (L b)) pp (pol b) det (fun i=>pol (F i))
    intro j
    rw [QP]
    exact normalized_relative_pair_score_nonpositive
      (fun t=>dot (Raw t b) (Raw t (F j))) (fun t=>Pr t b) (fun t=>Pr t (F j))
      (fun t=>s t b) (fun t=>s t (F j)) K (u b) (u (F j)) (L b) (L (F j))
      (rel _ _ (Ne.symm (finExcept_avoids b j))) (fun t=>s0 t b) (fun t=>s0 t (F j))
      (wL b) (wL _) (by rw [bz,AwgnFieldToolkit.zero_mul]) (zL b) (zL _)
  · exact Or.inr (Or.inr (Or.inl ⟨b,bz,others,by grind only⟩))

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
