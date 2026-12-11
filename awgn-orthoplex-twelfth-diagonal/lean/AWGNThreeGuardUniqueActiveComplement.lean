import AWGNThreeGuardSeparatedFace
import AWGNOmitFamilyIndex

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)

set_option maxHeartbeats 5500000 in
theorem three_guard_unique_active_complement {d k : Nat}
    (D : Fin 3→Fin d→R) (DI : CoordinateIndependent D)
    (c : Fin 3→R) (c0 : ∀ j,0≤c j) (act : ∃ j,0<c j) (unique : ∀ u v,0<c u→0<c v→u=v)
    (cross : ∀ j k,c j=0→0<c k→dot (D j) (D k)=0)
    (x : Fin d→R) (xe : x=(fun l=> -(coordinates D c l)))
    (y : Fin k→Fin d→R) (b : Fin k→Fin 3→R)
    (be : ∀ i,y i=(fun l=> -(coordinates D (b i) l)))
    (ort : ∀ j,0<c j→∀ i,dot (D j) (y i)=0) :
    ∃ e : Fin 3,0<c e ∧ x=(fun j=> -(c e*D e j)) ∧
      (∀ j : Fin 2,dot (D ((omitFamilyIndex e) j)) (D e)=0) ∧
      (∀ i, b i e=0 ∧ y i=(fun l=> -(coordinates (fun j=>D ((omitFamilyIndex e) j))
        (fun j=>b i ((omitFamilyIndex e) j)) l))) := by
  classical
  obtain ⟨e,ep⟩ := act
  let z := omitFamilyIndex e
  have ez j : z j≠e := omitFamilyIndex_not e j
  have zi : Function.Injective z := omitFamilyIndex_inj e
  have cv j (h : j≠e) : c j=0 := by
    apply Classical.byContradiction
    intro no
    have p : 0<c j := by have g:=c0 j;grind only
    exact h (unique j e p ep)
  have bzero i : b i e=0 := orthogonal_polar_vectors_disjoint_supports D DI c (b i) c0 cross
    (fun j p=>by
      have go := ort j p i
      rw [be i,show (fun l=> -(coordinates D (b i) l))=(fun l=>(-1:R)*coordinates D (b i) l)
        by funext l;grind only,dot_scale_right_real] at go
      grind only) e ep
  refine ⟨e,ep,?_,(fun j=>cross _ _ (cv _ (ez j)) ep),fun i=>⟨bzero i,?_⟩⟩
  · rw [xe,three_guard_singleton_coordinates D c e cv]
  · have z01 : z 0≠z 1 := by
      intro e
      have H := zi e
      have ne : (0:Fin 2)≠1 := by decide
      exact ne H
    have zz : twoGuardFace (z 0) (z 1)=z := by
      funext j
      refine Fin.cases (motive:=fun j=>twoGuardFace (z 0) (z 1) j=z j) rfl (fun q=>?_) j
      have h : q=(0:Fin 1) := Subsingleton.elim _ _
      subst q
      rfl
    rw [be i,two_guard_face_coordinates D (b i) z01 (ez 0) (ez 1) (bzero i),zz]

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
