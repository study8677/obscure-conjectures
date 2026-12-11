import AWGNWeightedMixedProfiles

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)

theorem compact_normal_weight_zero_gives_positive_score {n : Nat}
    (v : Fin (n+2)→R) (hn : ∀ i : Fin n,v (Fin.castAdd 2 i)=0)
    (mass : coordSize v=1) :
    0<PlanarAux.score (arbitraryOppositePoint v) (arbitraryOppositePoint v) := by
  let p := arbitraryOppositePoint v
  apply PlanarAux.planar_positive_anchor_norm p
  by_cases H : p.x≠0
  · exact Or.inl H
  · refine Or.inr (fun hy=>?_)
    have hx : p.x=0 := by grind
    have G : v=fun _=>0 := by
      funext j
      refine Fin.addCases (fun i=>hn i) (fun i=>?_) j
      have E : i=0 ∨ i=1 := by omega
      rcases E with E|E <;> subst i
      · exact hx
      · exact hy
    rw [G] at mass
    unfold coordSize at mass
    simp [realAbs,AwgnFieldProjection.finSum_zero] at mass <;> grind

/-- The weighted centroid profiles of any block sizes can have at most four
heavy rays as long as their common normal space is two-dimensional. -/
theorem no_five_heavy_normalized_centroids {m n : Nat}
    (ω : Fin m→R) (v : Fin m→Fin (n+2)→R)
    (hn : ∀ i (l : Fin n),v i (Fin.castAdd 2 l)=0)
    (mass : ∀ i,ω i+coordSize (v i)=1)
    (cross : ∀ i j,i≠j→ω i=0→dot (v i) (v j)≤0)
    (f : Fin 5→Fin m) (inj : ∀ i j,f i=f j→i=j)
    (heavy : ∀ i,ω (f i)=0) : False := by
  let z := fun i=>arbitraryOppositePoint (v (f i))
  apply PlanarAux.no_five_unnormalized_nonacute z
  · intro i
    apply compact_normal_weight_zero_gives_positive_score _ (hn (f i))
    have E := mass (f i)
    rwa [heavy i,AwgnFieldToolkit.zero_add] at E
  · intro i j ne
    change PlanarAux.score (arbitraryOppositePoint (v (f i))) (arbitraryOppositePoint (v (f j)))≤0
    rw [←arbitrary_opposite_point_score (hn (f i))]
    exact cross (f i) (f j) (fun E=>ne (inj i j E)) (heavy i)

theorem finite_normal_profile_polar {m n : Nat}
    (ω : Fin m→R) (v : Fin m→Fin (n+2)→R)
    (hn : ∀ i (l : Fin n),v i (Fin.castAdd 2 l)=0)
    (cross : ∀ i j,i≠j→ω i=0→dot (v i) (v j)≤0)
    (i j : Fin m) (hi : ω i=0) (hj : 0<ω j) :
    PlanarAux.score (arbitraryOppositePoint (v i))
      (arbitraryOppositePoint (fun l=>v j l/ω j))≤0 := by
  have ne : i≠j := by
    intro E
    rw [E] at hi
    grind
  have S := cross i j ne hi
  rw [arbitrary_opposite_point_score (hn i)] at S
  have E₁ : v j (Fin.natAdd n (0:Fin 2))/ω j*ω j=v j (Fin.natAdd n (0:Fin 2)) :=
    AwgnFieldToolkit.div_mul_cancel (by grind)
  have E₂ : v j (Fin.natAdd n (1:Fin 2))/ω j*ω j=v j (Fin.natAdd n (1:Fin 2)) :=
    AwgnFieldToolkit.div_mul_cancel (by grind)
  apply PlanarAux.planar_le_of_pos_mul_right hj
  unfold PlanarAux.score arbitraryOppositePoint at S ⊢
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
