import AWGNSixthStructure
import AWGNSingletonDeletionGeometry

namespace AwgnFieldProjection
open AwgnCompletion
local notation "R" => RatCompletion

theorem connected_regular_pair_correlation {d : Nat}
    (Y : Fin 2→Fin d→R) (hY : ConnectedUnitBlock (⟨2,Y⟩ : VectorBlock R d))
    (ind : CoordinateIndependent Y) :
    let c := dot (Y 1) (Y 0)
    c<0 ∧ 0<1-c*c := by
  intro c
  have neg : c<0 := by
    by_cases D : c<0
    · exact D
    · have z : ∀ j,Walk (codeGram Y) 0 j→j=0 := by
        intro j h
        induction h with
        | zero => rfl
        | @step i j h hij hn ih =>
          have q : j=0 ∨ j=1 := by omega
          rcases q with e|e
          · exact e
          · subst j
            subst i
            have H : codeGram Y 0 1= c := dot_comm _ _
            exact False.elim (D (H ▸ hn))
      have H := z 1 (hY.conn 0 1)
      omega
  let u := fun j=>Y 1 j-c*Y 0 j
  have sq : dot u u=1-c*c := by
    have e : u=vectorMix (Y 1) (Y 0) 1 (-c) := by funext j;dsimp [u,vectorMix];grind only
    rw [e,vector_mix_dot,dot_comm (Y 0) (Y 1)]
    have h0 := hY.unit 0
    have h1 := hY.unit 1
    change dot (Y 0) (Y 0)=1 at h0
    change dot (Y 1) (Y 1)=1 at h1
    rw [h0,h1]
    dsimp [c]; grind only
  have Z := dot_self_nonneg u
  rw [sq] at Z
  refine ⟨neg,?_⟩
  by_cases hz : 1-c*c=0
  · have E := dot_self_eq_zero u (sq.trans hz)
    let w : Fin 2→R := Fin.cases (-c) (fun _=>1)
    have zz j : coordinates Y w j=0 := by
      have A := E j
      unfold coordinates
      rw [finSum_succ (n:=1),finSum_succ (n:=0),finSum_zero_size]
      change (-c)*Y 0 j+(1*Y 1 j+0)=0
      dsimp [u] at A
      grind only
    have Q := ind w zz 1
    change (1:R)=0 at Q
    grind only
  · grind only

theorem origin_singleton_pack {m d : Nat} {V : Fin m→Fin d→R} {L}
    (O : OriginData V L) (B : VectorBlock R d) (e : L=[B]) :
    ∃ ix : Fin B.count→Fin m,(∀ t,B.vector t=V (ix t)) ∧ O.flatten=List.ofFn ix := by
  subst L
  cases O with
  | cons ix hx tail =>
    cases tail with
    | nil => exact ⟨ix,hx,by simp [OriginData.flatten]⟩

/-- Locate both original indices of the only regular component and
certify their strict negative, non-antipodal limiting score. -/
theorem sole_regular_pair_original {m d : Nat} {V : Fin m→Fin d→R} {L}
    {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (ho : L.Pairwise orthogBlocks)
    (hc : ∀ b∈L,ConnectedUnitBlock b)
    (B : VectorBlock R d) (br : C.regularBlocks=[B]) (bc : B.count=2) :
    ∃ i j : Fin m,i≠j ∧ dot (V j) (V i)<0 ∧
      0<1-dot (V j) (V i)*dot (V j) (V i) ∧
      (∀ k,k≠i→k≠j→dot (V k) (V i)=0 ∧ dot (V k) (V j)=0) := by
  have br' : B∈C.regularBlocks := by simp [br]
  have Bm : B∈L := C.whole_reorder.symm.subset (List.mem_append.mpr (Or.inl br'))
  have ind := C.kept_summary.2.2.1 B (C.kept_reorder.symm.subset (List.mem_append.mpr (Or.inl br')))
  let OR := C.regularOrigins
  obtain ⟨ix,hix,eq⟩ := origin_singleton_pack OR B br
  cases B with
  | mk n Y =>
    change n=2 at bc
    subst n
    let i := ix 0
    let j := ix 1
    have hi : Y 0=V i := hix 0
    have hj : Y 1=V j := hix 1
    have hY := hc _ Bm
    have H := connected_regular_pair_correlation Y hY ind
    dsimp only at H
    rw [hi,hj] at H
    have ij : i≠j := by
      intro E
      have Neg := H.1
      have U := hY.unit 0
      change dot (Y 0) (Y 0)=1 at U
      rw [hi] at U
      rw [←E,U] at Neg
      grind only
    refine ⟨i,j,ij,H.1,H.2,?_⟩
    intro k ki kj
    have notreg : k∉OR.flatten := by
      rw [eq,List.mem_ofFn]
      rintro ⟨a,rfl⟩
      change Fin 2 at a
      have e : a=0 ∨ a=1 := by omega
      rcases e with e|e <;> subst a
      · exact ki rfl
      · exact kj rfl
    have M := (C.origin_partition.symm.trans full).symm.subset (List.mem_finRange k)
    rw [List.append_assoc] at M
    have MS := C.singular_only_origin_partition.symm.subset (List.mem_append.mp M |>.resolve_left notreg)
    obtain ⟨D,Dm,l,hl⟩ := origin_mem_recovers C.singularOrigins k MS
    have ort := (C.split_orthogonality ho).2.2 _ br' D Dm
    exact ⟨by rw [←hl,←hi,dot_comm];exact ort 0 l,by rw [←hl,←hj,dot_comm];exact ort 1 l⟩

end AwgnFieldProjection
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
