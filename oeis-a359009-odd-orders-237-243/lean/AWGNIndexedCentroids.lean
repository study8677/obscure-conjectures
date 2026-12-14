import AWGNPhysicalRankKEnergy
import AWGNActualNormalBranch

namespace AwgnCompletion
open AwgnFieldProjection (OriginData IndexedRank VectorBlock countSites gathered
  CoordinateIndependent dot dot_comm coordinates finSum)
local notation "R" => RatCompletion

structure CentroidBlock (m : Nat) where
  n : Nat
  ix : Fin (n+1)→Fin m
  q : Fin (n+1)→R

noncomputable def centroidBlocks {m d : Nat} {V : Fin m→Fin d→R} {L} {O : OriginData V L} :
    IndexedRank V O→List (CentroidBlock m) := by
  intro C
  induction C with
  | nil => exact []
  | @cons B L ix hx tail K C ih =>
    cases K with
    | regular => exact ih
    | @singular n A q hp hm hd hu ht => exact ⟨n,ix,q⟩::ih

def CentroidBlock.points {m d : Nat} (B : CentroidBlock m) (X : Nat→Fin m→Fin d→R)
    (t : Nat) : Fin (B.n+1)→Fin d→R := fun i=>X t (B.ix i)

noncomputable def CentroidBlock.center {m d : Nat} (B : CentroidBlock m) (X : Nat→Fin m→Fin d→R)
    (t : Nat) : Fin d→R := movingAffineCentroid (B.points X) t

noncomputable def CentroidBlock.weight {m d : Nat} (B : CentroidBlock m) (X : Nat→Fin m→Fin d→R)
    (t : Nat) : Fin (B.n+1)→R := movingAffineWeights (B.points X) t

theorem centroid_blocks_count {m d : Nat} {V : Fin m→Fin d→R} {L} {O : OriginData V L}
    (C : IndexedRank V O) : (centroidBlocks C).length=C.singularCount := by
  induction C with
  | nil => rfl
  | cons K rest ih =>
    cases K with
    | regular => simpa [centroidBlocks,IndexedRank.singularCount,AwgnFieldProjection.BlockRank.rankLost] using ih
    | singular =>
      change (centroidBlocks rest).length+1=1+rest.singularCount
      omega

theorem centroid_blocks_indices {m d : Nat} {V : Fin m→Fin d→R} {L} {O : OriginData V L}
    (C : IndexedRank V O) :
    (centroidBlocks C).flatMap (fun B=>List.ofFn B.ix)=C.singularOrigins.flatten := by
  induction C with
  | nil => rfl
  | cons K rest ih =>
    cases K with
    | regular => exact ih
    | singular =>
      rename_i ix hx
      change List.ofFn ix++(centroidBlocks rest).flatMap (fun B=>List.ofFn B.ix)=
        List.ofFn ix++rest.singularOrigins.flatten
      rw [ih]

theorem centroid_block_limit_data {m d : Nat} {V : Fin m→Fin d→R} {L} {O : OriginData V L}
    (C : IndexedRank V O) (B : CentroidBlock m) (hB : B∈centroidBlocks C) :
    (∀ i,0<B.q i ∧ 2*B.q i≤1) ∧ finSum B.q=1 ∧
      (∀ j,coordinates (fun i=>V (B.ix i)) B.q j=0) ∧
      ∀ c,(∀ j,coordinates (fun i=>V (B.ix i)) c j=0) → ∃ a,∀ i,c i=a*B.q i := by
  induction C with
  | nil => simp [centroidBlocks] at hB
  | @cons U L ix hx rest K C ih =>
    cases K with
    | regular => exact ih hB
    | @singular n A q hp hm hd hu ht =>
      rcases List.mem_cons.mp hB with E|E
      · subst B
        have F : (fun i=>V (ix i))=A := (funext hx).symm
        change (∀ i,0<q i ∧ 2*q i≤1) ∧ finSum q=1 ∧
          (∀ j,coordinates (fun i=>V (ix i)) q j=0) ∧
          ∀ c,(∀ j,coordinates (fun i=>V (ix i)) c j=0) → ∃ a,∀ i,c i=a*q i
        rw [F]
        exact ⟨hp,hm,hd,hu⟩
      · exact ih E

theorem centroid_block_sites_singular {m d : Nat} {V : Fin m→Fin d→R} {L} {O : OriginData V L}
    (C : IndexedRank V O) (B : CentroidBlock m) (hB : B∈centroidBlocks C) (i : Fin (B.n+1)) :
    B.ix i∈C.singularOrigins.flatten := by
  rw [←centroid_blocks_indices C]
  exact List.mem_flatMap.mpr ⟨B,hB,List.mem_ofFn.mpr ⟨i,rfl⟩⟩

theorem actual_centroid_limits {m d : Nat} {V : Fin m→Fin d→R} {L}
    {O : OriginData V L} (C : IndexedRank V O) (ho : L.Pairwise AwgnFieldProjection.orthogBlocks)
    (X : Nat→Fin m→Fin d→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (B : CentroidBlock m) (hB : B∈centroidBlocks C) :
    let W := fun t i=>X t (C.regularOrigins.orderedIx i)
    let Y := fun t i=>movingResidual W (fun t=>X t i) t
    (∀ i,RealConverges (fun t=>B.weight Y t i) (B.q i)) ∧
    (∀ j,RealConverges (fun t=>B.center Y t j) 0) ∧
    ∃ N,∀ t,N≤t→(∀ i,0<B.weight Y t i) ∧
      (∀ i,dot (affineDifferences (B.points Y t) i) (B.center Y t)=0) ∧
      (∀ i,dot (W t i) (B.center Y t)=0) := by
  intro W Y
  let W0 := fun i=>V (C.regularOrigins.orderedIx i)
  let B0 := fun i=>V (B.ix i)
  have hiW : CoordinateIndependent W0 := by
    rw [show W0=gathered C.regularBlocks from (funext C.regularOrigins.orderedIx_gathered).symm]
    exact (C.split_kept_independence ho).1
  have hW : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j) := fun i=>hX _
  have hY : ∀ i j,RealConverges (fun t=>B.points Y t i j) (B0 i j) :=
    fun i=>moving_residual_limit W W0 (fun t=>X t (B.ix i)) (B0 i) hiW hW (hX (B.ix i))
      (singular_original_orthogonal_regular C ho (B.ix i) (centroid_block_sites_singular C B hB i))
  obtain ⟨hp,hm,hd,hu⟩ := centroid_block_limit_data C B hB
  have weight := moving_affine_weights_limit (B.points Y) B0 B.q hY hm hd hu
  have center := moving_affine_centroid_limit (B.points Y) B0 B.q hY hd weight
  obtain ⟨N,hN⟩ := moving_affine_weights_eventually_positive (B.points Y) B.q (fun i=>(hp i).1) weight
  obtain ⟨J,hJ⟩ := moving_affine_centroid_eventually_orthogonal (B.points Y) B0 hY
    (affine_differences_independent B0 B.q hm hu)
  obtain ⟨K,hK⟩ := moving_residual_eventually_orthogonal W W0 hiW hW
  refine ⟨weight,center,N+J+K,fun t ht=>⟨hN t (by omega),hJ t (by omega),fun i=>?_⟩⟩
  have H := (moving_affine_centroid_weights (B.points Y) t).2
  change dot (W t i) (B.center Y t)=0
  rw [show B.center Y t=coordinates (B.points Y t) (B.weight Y t) from H.symm,
    AwgnFieldProjection.dot_coordinates]
  have U : ∀ j,dot (W t i) (B.points Y t j)=0 :=
    fun j=>hK t (by omega) (fun t=>X t (B.ix j)) i
  simp only [U,AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero]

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
