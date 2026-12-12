import AWGNAllSingularIndependentHeavy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnBisection (StrictSteps)

theorem nodup_list_get_inj {α : Type} {L : List α} (h : L.Nodup)
    (i j : Fin L.length) (E : L.get i=L.get j) : i=j := by
  have H := List.pairwise_iff_getElem.mp h
  apply Fin.ext
  by_cases A : i.val<j.val
  · exact False.elim (H i.val j.val i.isLt j.isLt A E)
  · by_cases B : j.val<i.val
    · exact False.elim (H j.val i.val j.isLt i.isLt B E.symm)
    · omega

noncomputable def extend_centroid_indexed {α : Type} {β : Type} (L : List α)
    (b : β) (f : Fin L.length→β) (B : α) : β := by
  classical
  exact if h : B∈L then f (Classical.choose (List.get_of_mem h)) else b

theorem extend_centroid_indexed_at {α β : Type} (L : List α) (hn : L.Nodup)
    (b : β) (f : Fin L.length→β) (i : Fin L.length) :
    extend_centroid_indexed L b f (L.get i) = f i := by
  classical
  unfold extend_centroid_indexed
  rw [dite_eq_left (L.get_mem i)]
  congr 1
  exact nodup_list_get_inj hn _ _ (Classical.choose_spec (List.get_of_mem (L.get_mem i)))

/-- Compact extraction on a finite family of actual centroid blocks. Values
outside the block family are defined only to make the maps total. -/
theorem extract_indexed_centroid_profiles {m d : Nat}
    (L : List (CentroidBlock m)) (hn : L.Nodup)
    (X : Nat→Fin m→Fin d→R) (T : Nat→R) :
    ∃ σ : Nat→Nat,StrictSteps σ ∧
    ∃ (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin d→R),
      (∀ t B,0≤w t B) ∧ (∀ B∈L,0≤ω B) ∧
      (∀ B∈L,RealConverges (fun t=>w t B) (ω B)) ∧
      (∀ B∈L,∀ j,RealConverges (fun t=>w t B*T (σ t)*B.center X (σ t) j) (v B j)) ∧
      (∀ B∈L,ω B+coordSize (v B)=1) ∧
      (∀ B∈L,0<ω B→∀ j,RealConverges (fun t=>T (σ t)*B.center X (σ t) j) (v B j/ω B)) := by
  classical
  let A := fun t (i : Fin L.length) j=>T t*(L.get i).center X t j
  obtain ⟨σ,hσ,a,u,a0,ha,hu,hm,_,hf⟩ := simultaneous_compact_mixed_scale A
  let w := fun t=>extend_centroid_indexed L 0 (compactSiteWeight (A (σ t)))
  let ω := extend_centroid_indexed L 0 a
  let v := extend_centroid_indexed L (fun _=>0) u
  have wa t i : w t (L.get i)=compactSiteWeight (A (σ t)) i :=
    extend_centroid_indexed_at L hn _ _ _
  have oa i : ω (L.get i)=a i := extend_centroid_indexed_at L hn _ _ _
  have va i : v (L.get i)=u i := extend_centroid_indexed_at L hn _ _ _
  refine ⟨σ,hσ,w,ω,v,?_,?_,?_,?_,?_,?_⟩
  · intro t B
    by_cases h : B∈L
    · obtain ⟨i,rfl⟩ := List.get_of_mem h
      rw [wa]
      exact AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _)
    · dsimp [w]
      unfold extend_centroid_indexed
      rw [dite_eq_right h]
      grind
  · intro B h
    obtain ⟨i,rfl⟩ := List.get_of_mem h
    rw [oa]
    exact (a0 i).1
  · intro B h
    obtain ⟨i,rfl⟩ := List.get_of_mem h
    simpa only [wa,oa] using ha i
  · intro B h j
    obtain ⟨i,rfl⟩ := List.get_of_mem h
    have E : (fun t=>w t (L.get i)*T (σ t)*(L.get i).center X (σ t) j)=
        (fun t=>compactSiteWeight (A (σ t)) i*A (σ t) i j) := by
      funext t
      rw [wa]
      dsimp [A]
      grind
    rw [E,va]
    exact hu i j
  · intro B h
    obtain ⟨i,rfl⟩ := List.get_of_mem h
    simpa only [oa,va] using hm i
  · intro B h bp j
    obtain ⟨i,rfl⟩ := List.get_of_mem h
    rw [oa] at bp
    simpa only [A,oa,va] using hf i bp j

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
