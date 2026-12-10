import AWGNWeightedFrameAxisBudget

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_coordinates coordinates finSum IndexedRank OriginData)

theorem moving_coordinates_limit_aux {a d : Nat} (X : Nat→Fin a→Fin d→R)
    (U : Fin a→Fin d→R) (c : Nat→Fin a→R) (v : Fin a→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (U i j))
    (hc : ∀ i,RealConverges (fun t=>c t i) (v i)) :
    ∀ j, RealConverges (fun t=>coordinates (X t) (c t) j) (coordinates U v j) := by
  intro j
  exact limit_finSum _ _ (fun i=>limit_mul _ _ _ _ (hc i) (hX i j))

/-- Every real singular block admits moving difference rows that have
bounded coefficients, strictly positive limiting norms, and zero products
with its own center. This is valid for triples as well as pairs. -/
theorem singular_block_moving_frame {m d : Nat}
    {V : Fin m→Fin d→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (B : CentroidBlock m) (bm : B∈centroidBlocks C)
    (X : Nat→Fin m→Fin d→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) :
    let D := fun t=>affineDifferences (B.points X t)
    let D0 := affineDifferences (fun i=>V (B.ix i))
    ∃ (c : Nat→Fin B.n→Fin B.n→R) (c0 : Fin B.n→Fin B.n→R),
      (∀ i j,RealConverges (fun t=>c t i j) (c0 i j)) ∧
      (∀ i j,RealConverges (fun t=>coordinates (D t) (c t i) j) (coordinates D0 (c0 i) j)) ∧
      (∀ i,0<dot (coordinates D0 (c0 i)) (coordinates D0 (c0 i))) ∧
      ∃ N,∀ t,N≤t→
        (∀ i j,i≠j→dot (coordinates (D t) (c t i)) (coordinates (D t) (c t j))=0) ∧
        (∀ i,dot (coordinates (D t) (c t i)) (B.center X t)=0) := by
  intro D D0
  obtain ⟨_,hm,_,hu⟩ := centroid_block_limit_data C B bm
  have hi : AwgnFieldProjection.CoordinateIndependent D0 := affine_differences_independent _ B.q hm hu
  have hd i j : RealConverges (fun t=>D t i j) (D0 i j) :=
    limit_sub _ _ _ _ (hX (B.ix i.succ) j) (hX (B.ix 0) j)
  obtain ⟨c,c0,hc,hpos,N,H⟩ := moving_orthogonal_rows_from_independent_limit D D0 hi hd
  obtain ⟨M,J⟩ := moving_residual_eventually_orthogonal D D0 hi hd
  refine ⟨c,c0,hc,fun i=>moving_coordinates_limit_aux D D0 (fun t=>c t i) (c0 i) hd (hc i),
    hpos,N+M,fun t ht=>⟨H t (by omega),?_⟩⟩
  intro i
  rw [dot_comm,dot_coordinates]
  have E l : dot (B.center X t) (D t l)=0 := by
    rw [dot_comm]
    exact J t (by omega) (fun t=>B.points X t 0) l
  simp only [E,AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero]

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
