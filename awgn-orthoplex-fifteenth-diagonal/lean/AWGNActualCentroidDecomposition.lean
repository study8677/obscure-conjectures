import AWGNIndexedCentroids

namespace AwgnCompletion
open AwgnFieldProjection (OriginData IndexedRank countSites gathered CoordinateIndependent dot dot_comm
  dot_sub coordinates dot_coordinates finSum)
local notation "R" => RatCompletion

theorem limit_diff_on_singular_sites {m d : Nat} {V : Fin m→Fin d→R} {L}
    {O : OriginData V L} (C : IndexedRank V O) (X : Nat→Fin m→Fin d→R)
    (hX : ∀ i∈C.singularOrigins.flatten,∀ j,RealConverges (fun t=>X t i j) (V i j)) :
    ∀ i j,RealConverges (fun t=>diffVector C (X t) i j) (diffVector C V i j) := by
  induction C with
  | nil => exact fun i=>Fin.elim0 i
  | @cons B L ix hx tail K C ih =>
    cases K with
    | regular => exact ih hX
    | @singular n U q hp hm hd hu ht =>
      intro i j
      let Z := fun (Y : Fin m→Fin d→R) (i : Fin n) z=>Y (ix i.succ) z-Y (ix 0) z
      have hT := ih (fun l hl=>hX l (List.mem_append.mpr (Or.inr hl)))
      have hB p := hX (ix p) (List.mem_append.mpr (Or.inl (List.mem_ofFn.mpr ⟨p,rfl⟩)))
      change RealConverges
        (fun t=>AwgnFieldProjection.joinVectors (Z (X t)) (diffVector C (X t)) i j)
        (AwgnFieldProjection.joinVectors (Z V) (diffVector C V) i j)
      refine Fin.addCases (fun k : Fin n=>?_) (fun k=>?_) i
      · simpa only [AwgnFieldProjection.BlockRank.kept,AwgnFieldProjection.joinVectors,
          Fin.addCases_left,Z] using limit_sub _ _ _ _ (hB k.succ j) (hB 0 j)
      · simpa only [AwgnFieldProjection.BlockRank.kept,AwgnFieldProjection.joinVectors,
          Fin.addCases_right] using hT k j

noncomputable def normalResidualPart {n d : Nat} (D : Nat→Fin n→Fin d→R)
    (x : Nat→Fin d→R) (t : Nat) : Fin d→R :=
  coordinates (D t) (movingCoefficients D x t)

theorem actual_rank_one_centroid_decomposition {m d k : Nat} {V : Fin m→Fin d→R} {L}
    {O : OriginData V L} (C : IndexedRank V O) (hm : countSites L=d+k)
    (hr : C.singularCount=k+1) (ho : L.Pairwise AwgnFieldProjection.orthogBlocks)
    (X : Nat→Fin m→Fin d→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) :
    let W := fun t i=>X t (C.regularOrigins.orderedIx i)
    let Y := fun t i=>movingResidual W (fun t=>X t i) t
    let D := fun t=>diffVector C (Y t)
    ∃ z : Nat→Fin d→R,∃ z0 : Fin d→R,
      (∃ j,z0 j≠0) ∧ (∀ j,RealConverges (fun t=>z t j) (z0 j)) ∧
      ∀ B∈centroidBlocks C,∃ N,∀ t,N≤t→
        ∃ δ:R, (∀ j,B.center Y t j=δ*z t j+normalResidualPart D (B.center Y) t j) ∧
          dot (z t) (normalResidualPart D (B.center Y) t)=0 := by
  intro W Y D
  obtain ⟨z,z0,hn,hz,A,hA⟩ := physical_second_branch_normal C hm hr ho X hX
  let W0 := fun i=>V (C.regularOrigins.orderedIx i)
  let D0 := diffVector C V
  have hW : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j) := fun i=>hX _
  have hiW : CoordinateIndependent W0 := by
    rw [show W0=gathered C.regularBlocks from (funext C.regularOrigins.orderedIx_gathered).symm]
    exact (C.split_kept_independence ho).1
  have hY : ∀ i∈C.singularOrigins.flatten,∀ j,RealConverges (fun t=>Y t i j) (V i j) :=
    fun i hi=>moving_residual_limit W W0 (fun t=>X t i) (V i) hiW hW (hX i)
      (singular_original_orthogonal_regular C ho i hi)
  have hD : ∀ i j,RealConverges (fun t=>D t i j) (D0 i j) :=
    limit_diff_on_singular_sites C Y hY
  obtain ⟨J,hJ⟩ := moving_residual_eventually_orthogonal D D0
    (diff_vector_independent C ho) hD
  obtain ⟨K,hK⟩ := moving_residual_eventually_orthogonal W W0 hiW hW
  refine ⟨z,z0,hn,hz,fun B hB=>?_⟩
  obtain ⟨_,_,N,hN⟩ := actual_centroid_limits C ho X hX B hB
  refine ⟨A+J+K+N,fun t ht=>?_⟩
  obtain ⟨hZW,hZD,_,rep⟩ := hA t (by omega)
  let u := B.center Y
  let p := normalResidualPart D u t
  let v := movingResidual D u t
  have hDW i j : dot (W t i) (D t j)=0 :=
    diff_vector_orthogonal_of_sites C (Y t) (W t i)
      (fun a _=>hK t (by omega) (fun t=>X t a) i) j
  have hWP i : dot (W t i) p=0 := by
    change dot (W t i) (coordinates (D t) (movingCoefficients D u t))=0
    rw [dot_coordinates]
    simp only [hDW,AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero]
  have hvE : v=fun j=>u t j-p j := rfl
  have hWV i : dot (W t i) v=0 := by
    have H := (hN t (by omega)).2.2 i
    change dot (W t i) (u t)=0 at H
    rw [hvE,dot_sub,H,hWP]
    grind
  obtain ⟨δ,hδ⟩ := rep v hWV (hJ t (by omega) u)
  refine ⟨δ,fun j=>?_,?_⟩
  · have H := hδ j
    rw [hvE] at H
    change u t j=δ*z t j+p j
    grind
  · change dot (z t) (coordinates (D t) (movingCoefficients D u t))=0
    rw [dot_coordinates]
    have H i : dot (z t) (D t i)=0 := (dot_comm _ _).trans (hZD i)
    simp only [H,AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero]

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
