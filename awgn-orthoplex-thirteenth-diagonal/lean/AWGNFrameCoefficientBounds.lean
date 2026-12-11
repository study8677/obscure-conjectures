import AWGNMovingFrameNormalization

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)

theorem moving_coefficient_l1_limit {n : Nat} (c : Nat→Fin n→R)
    (c0 : Fin n→R) (hc : ∀ i,RealConverges (fun t=>c t i) (c0 i)) :
    RealConverges (fun t=>coordSize (c t)) (coordSize c0) := by
  exact limit_finSum _ _ (fun i=>limit_real_abs_general _ _ (hc i))

/-- The coefficient L1 cap can be shared by any finite list of component
frames, even when their numbers of rows are different. -/
theorem moving_frame_coefficients_uniform {α : Type} (L : List α) (n : α→Nat)
    (c : ∀ b, Nat→Fin (n b)→Fin (n b)→R) (v : ∀ b,Fin (n b)→Fin (n b)→R)
    (h : ∀ b∈L,∀ i j,RealConverges (fun t=>c b t i j) (v b i j)) :
    ∃ B:R,0<B ∧ ∃ N,∀ t,N≤t→∀ b∈L,∀ i,coordSize (c b t i)≤B := by
  let Z := fun (_ : Nat) (b : Fin L.length)=>L.get b
  let F := fun B t (b : Fin L.length)=>∀ i,coordSize (c (Z t b) t i)≤B
  obtain ⟨B,hB,N,H⟩ : ∃ B:R,0<B ∧ ∃ N,∀ t,N≤t→∀ i,F B t i := by
    apply uniform_finite_boxes F
    · intro B C t i q f j
      exact AwgnFieldToolkit.le_trans (f j) q
    · intro b
      apply uniform_finite_boxes (fun B t i=>coordSize (c (L.get b) t i)≤B)
      · intro B C t i q f
        exact AwgnFieldToolkit.le_trans f q
      · intro j
        have hc := moving_coefficient_l1_limit (fun t=>c (L.get b) t j)
          (v (L.get b) j) (h (L.get b) (L.get_mem b) j)
        obtain ⟨B,hB,N,H⟩ := eventual_bound _ _ hc
        exact ⟨B,hB,N,fun t ht=>(H t ht).2⟩
  refine ⟨B,hB,N,fun t ht b bm=>?_⟩
  obtain ⟨i,rfl⟩ := List.get_of_mem bm
  exact H t ht i

/-- Choose all unit frames in one family with a common eventual
coefficient cap, despite the differing component sizes. -/
theorem all_centroid_unit_frames_common_tail {m d : Nat}
    {V : Fin m→Fin d→R} {L} {O : AwgnFieldProjection.OriginData V L}
    (C : AwgnFieldProjection.IndexedRank V O)
    (X : Nat→Fin m→Fin d→R) (hx : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) :
    ∃ (c : ∀ B : CentroidBlock m,Nat→Fin B.n→Fin B.n→R)
      (c0 : ∀ B : CentroidBlock m,Fin B.n→Fin B.n→R),
      (∀ B∈centroidBlocks C,∀ i j,RealConverges (fun t=>c B t i j) (c0 B i j)) ∧
      ∃ M:R,0<M ∧ ∃ N,∀ t,N≤t→∀ B∈centroidBlocks C,
        let e := fun i=>AwgnFieldProjection.coordinates (affineDifferences (B.points X t)) (c B t i)
        (∀ i,coordSize (c B t i)≤M ∧ dot (e i) (e i)=1 ∧ dot (e i) (B.center X t)=0) ∧
        (∀ i j,i≠j→dot (e i) (e j)=0) := by
  classical
  let f := fun B hb=>singular_block_moving_unit_frame C B hb X hx
  let c := fun B=>if hb : B∈centroidBlocks C then Classical.choose (f B hb) else fun _ _ _=>0
  let c0 := fun B=>if hb : B∈centroidBlocks C then Classical.choose (Classical.choose_spec (f B hb)) else fun _ _=>0
  have hw B (bm : B∈centroidBlocks C) :
      (∀ i j,RealConverges (fun t=>c B t i j) (c0 B i j)) ∧
      ∃ N,∀ t,N≤t→
        let e := fun i=>AwgnFieldProjection.coordinates (affineDifferences (B.points X t)) (c B t i)
        (∀ i,dot (e i) (e i)=1) ∧ (∀ i j,i≠j→dot (e i) (e j)=0) ∧
        (∀ i,dot (e i) (B.center X t)=0) := by
    simpa only [c,c0,dite_eq_left bm] using Classical.choose_spec (Classical.choose_spec (f B bm))
  obtain ⟨B,hB,J,H⟩ := moving_frame_coefficients_uniform (centroidBlocks C) CentroidBlock.n c c0
    (fun D dm=>(hw D dm).1)
  let l := centroidBlocks C
  let P := fun t (i : Fin l.length)=>
    let D := l.get i
    let e := fun j=>AwgnFieldProjection.coordinates (affineDifferences (D.points X t)) (c D t j)
    (∀ j,dot (e j) (e j)=1) ∧ (∀ j k,j≠k→dot (e j) (e k)=0) ∧
      (∀ j,dot (e j) (D.center X t)=0)
  obtain ⟨M,HM⟩ := general_finite_common_tail P (fun i=>(hw (l.get i) (l.get_mem i)).2)
  refine ⟨c,c0,fun D dm=>(hw D dm).1,B,hB,J+M,fun t nt D dm=>?_⟩
  obtain ⟨i,rfl⟩ := List.get_of_mem dm
  obtain ⟨u,o,z⟩ := HM t (by omega) i
  exact ⟨fun j=>⟨H t (by omega) (l.get i) dm j,u j,z j⟩,o⟩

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
