import AWGNWeightedFiniteSides

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum finSum_scale
  IndexedRank OriginData orthogBlocks)

theorem convex_cross_score_upper {a b d : Nat}
    (X : Fin a→Fin d→R) (Y : Fin b→Fin d→R) (p : Fin a→R) (q : Fin b→R)
    (hp : ∀ i,0≤p i) (hq : ∀ j,0≤q j) (pm : finSum p=1) (qm : finSum q=1)
    (s K : R) (cap : ∀ i j,s*dot (X i) (Y j)≤K) :
    s*dot (coordinates X p) (coordinates Y q)≤K := by
  rw [←weighted_cross_centroid_score]
  have M := AwgnFieldProjection.finSum_le
    (fun i=>finSum (fun j=>p i*q j*(s*dot (X i) (Y j))))
    (fun i=>finSum (fun j=>p i*q j*K))
    (fun i=>AwgnFieldProjection.finSum_le _ _ (fun j=>by
      exact AwgnFieldToolkit.mul_le_mul_of_nonneg_left (cap i j)
        (AwgnFieldToolkit.mul_nonneg (hp i) (hq j))))
  have Eq (i : Fin a) : finSum (fun j=>p i*q j*K)=K*p i := by
    have F : (fun j=>p i*q j*K)=(fun j=>(K*p i)*q j) := by funext j;grind
    rw [F,finSum_scale,qm]
    grind
  simp only [Eq] at M
  rw [finSum_scale,pm] at M
  grind

theorem all_singular_centroid_cross_cap {m d : Nat}
    {V : Fin m→Fin d→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks)
    (X : Nat→Fin m→Fin d→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (T : Nat→R) (K : R) (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K) :
    ∃ N,∀ t,N≤t→∀ B∈centroidBlocks C,∀ D∈centroidBlocks C,B≠D →
      dot (fun j=>T t*B.center X t j) (fun j=>T t*D.center X t j)≤K := by
  obtain ⟨N,H⟩ := all_singular_centroid_weight_bounds C reg X hX ho 1 (by grind)
  have sys := singular_only_centroid_sites_nodup C reg hfull
  refine ⟨N,fun t nt B Bm D Dm BD=>?_⟩
  rw [dot_scale_left_real,dot_scale_right_real]
  have Bc := (moving_affine_centroid_weights (B.points X) t).2
  have Dc := (moving_affine_centroid_weights (D.points X) t).2
  change coordinates (B.points X t) (B.weight X t)=B.center X t at Bc
  change coordinates (D.points X t) (D.weight X t)=D.center X t at Dc
  rw [←Bc,←Dc]
  have P := convex_cross_score_upper (B.points X t) (D.points X t)
    (B.weight X t) (D.weight X t)
      ((H t nt).1 B Bm) ((H t nt).1 D Dm)
      (moving_affine_centroid_weights (B.points X) t).1
      (moving_affine_centroid_weights (D.points X) t).1 ((T t)*(T t)) K
      (fun i j=>cap t _ _ (two_centroid_blocks_disjoint (centroidBlocks C) sys B D Bm Dm BD i j))
  grind

/-- Eventual version of nonacute cross limits: no need to shift all
pointwise inputs to the support-weight tail before passing to the limit. -/
theorem mixed_profile_eventual_cross_nonpositive {m d : Nat}
    (X : Nat→Fin m→Fin d→R) (w : Nat→Fin m→R) (ω : Fin m→R)
    (v : Fin m→Fin d→R) (K : R)
    (hw : ∀ i,RealConverges (fun t=>w t i) (ω i))
    (hn : ∀ t i,0≤w t i)
    (hC : ∃ N,∀ t,N≤t→∀ i j,i≠j→dot (X t i) (X t j)≤K)
    (hL : ∀ i l,RealConverges (fun t=>w t i*X t i l) (v i l))
    {i j : Fin m} (ne : i≠j) (z : ω i=0) : dot (v i) (v j)≤0 := by
  obtain ⟨N,HN⟩ := hC
  have A := limit_dot (fun t l=>w t i*X t i l) (fun t l=>w t j*X t j l)
    (v i) (v j) (hL i) (hL j)
  have B := limit_mul _ _ _ _ (limit_mul _ _ _ _ (hw i) (hw j)) (limit_const K)
  rw [z,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_mul] at B
  apply limit_preserves_le _ _ _ _ A B
  refine ⟨N,fun t tN=>?_⟩
  rw [dot_scale_left_real,dot_scale_right_real]
  have J := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (HN t tN i j ne)
    (AwgnFieldToolkit.mul_nonneg (hn t i) (hn t j))
  grind


/-- Direct cross-polar estimate for actual weighted centroids. The cap
is eventually uniform across the finite block list; at a heavy anchor
the limiting weight product vanishes. -/
theorem all_singular_mixed_centroid_cross_nonpositive {m d : Nat}
    {V : Fin m→Fin d→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks)
    (X : Nat→Fin m→Fin d→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (T : Nat→R) (K : R) (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R)
    (v : CentroidBlock m→Fin d→R) (h0 : ∀ t B,0≤w t B)
    (hw : ∀ B∈centroidBlocks C,RealConverges (fun t=>w t B) (ω B))
    (hv : ∀ B∈centroidBlocks C,∀ j,RealConverges (fun t=>w t B*T t*B.center X t j) (v B j)) :
    ∀ B∈centroidBlocks C,∀ D∈centroidBlocks C,B≠D→ω B=0→dot (v B) (v D)≤0 := by
  obtain ⟨N,HN⟩ := all_singular_centroid_cross_cap C hfull reg ho X hX T K cap
  intro B Bm D Dm ne zero
  have A := limit_dot (fun t j=>w t B*T t*B.center X t j) (fun t j=>w t D*T t*D.center X t j)
    (v B) (v D) (hv B Bm) (hv D Dm)
  have Z := limit_mul _ _ _ _ (limit_mul _ _ _ _ (hw B Bm) (hw D Dm)) (limit_const K)
  rw [zero,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_mul] at Z
  apply limit_preserves_le _ _ _ _ A Z
  refine ⟨N,fun t nt=>?_⟩
  rw [dot_scale_left_real,dot_scale_right_real]
  have H := HN t nt B Bm D Dm ne
  rw [dot_scale_left_real,dot_scale_right_real] at H
  have P := AwgnFieldToolkit.mul_le_mul_of_nonneg_left H (AwgnFieldToolkit.mul_nonneg (h0 t B) (h0 t D))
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
