import AWGNWeightedHeavyDispatch

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot IndexedRank OriginData orthogBlocks countSites)

/-- The residual limit shapes after compact extraction from actual
centroid blocks. The two-ray case records positive opposite coefficients. -/
def WeightedHeavyResidual {m d : Nat} (base : List (CentroidBlock m)) (k : Nat)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin d→R) : Prop :=
  ∃ H F : List (CentroidBlock m), H.Nodup ∧ F.Nodup ∧ H⊆base ∧
    F⊆base ∧ (∀ B∈H,ω B=0) ∧ (∀ B∈F,0<ω B) ∧
    H.length+F.length=k+2 ∧
    ((∃ A B,H=[A,B] ∧ ∃ p q : R,0<p ∧ 0<q ∧ ∀ j,p*v A j+q*v B j=0)
      ∨ H.length=3 ∨ H.length=4)

/-- Starting with an arbitrary sequence (or any bad subsequence),
compactify all scaled centroids. The bounded, one-heavy, and two
independent-heavy cases already prove the target lower bound. -/
theorem all_singular_weighted_residual_reduction {m a k : Nat} (hk : 1≤k)
    {V : Fin m→Fin (a+2)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (hKept : countSites C.keptBlocks=a)
    (hRank : C.singularCount=k+2)
    (X : Nat→Fin m→Fin (a+2)→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (T : Nat→R) (hT : DivergesPositively T) (ht : ∀ t,0<T t)
    (K : R) (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (φ : R→R) (φ0 : ∀ u,0≤φ u) (φ1 : ∀ u,1+u≤φ u)
    (residual : ∀ (Y : Nat→Fin m→Fin (a+2)→R) (U : Nat→R),
      (∀ i j,RealConverges (fun t=>Y t i j) (V i j)) →
      DivergesPositively U → (∀ t,0<U t) →
      (∀ t i j,i≠j→(U t*U t)*dot (Y t i) (Y t j)≤K) →
      (∀ t i,dot (Y t i) (Y t i)=1) →
      ∀ (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (a+2)→R),
      (∀ t B,0≤w t B) → (∀ B∈centroidBlocks C,0≤ω B) →
      (∀ B∈centroidBlocks C,RealConverges (fun t=>w t B) (ω B)) →
      (∀ B∈centroidBlocks C,∀ j,RealConverges (fun t=>w t B*U t*B.center Y t j) (v B j)) →
      (∀ B∈centroidBlocks C,ω B+coordSize (v B)=1) →
      (∀ B∈centroidBlocks C,0<ω B→∀ j, RealConverges (fun t=>U t*B.center Y t j) (v B j/ω B)) →
      WeightedHeavyResidual (centroidBlocks C) k ω v →
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
        4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy φ (U t*U t) (Y t))
    (hu : ∀ t i,dot (X t i) (X t i)=1) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  apply eventual_lower_via_subsequence
  intro ζ hζ
  let B := centroidBlocks C
  have bn : B.Nodup := centroid_list_nodup_of_origins _ (singular_only_centroid_sites_nodup C reg hfull)
  obtain ⟨σ,hσ,w,ω,v,hw0,hω0,hw,hv,mass,finite⟩ :=
    extract_indexed_centroid_profiles B bn (fun t=>X (ζ t)) (fun t=>T (ζ t))
  let r := fun t=>ζ (σ t)
  let Y := fun t=>X (r t)
  let U := fun t=>T (r t)
  have hY i j : RealConverges (fun t=>Y t i j) (V i j) :=
    limit_along_strict_steps _ _ (limit_along_strict_steps _ _ (hX i j) ζ hζ) σ hσ
  have hU : DivergesPositively U :=
    divergence_along_strict_steps _ (divergence_along_strict_steps _ hT ζ hζ) σ hσ
  have hU0 t : 0<U t := ht (r t)
  have cu t i j (ne : i≠j) : (U t*U t)*dot (Y t i) (Y t j)≤K := cap (r t) i j ne
  have cv D (dm : D∈B) j : RealConverges (fun t=>w t D*U t*D.center Y t j) (v D j) := hv D dm j
  have cf D (dm : D∈B) (dp : 0<ω D) j :
      RealConverges (fun t=>U t*D.center Y t j) (v D j/ω D) := finite D dm dp j
  refine ⟨σ,?_⟩
  rcases weighted_centroid_compact_dispatch hk C hfull reg ho hKept hRank
    Y hY U hU hU0 K cu w ω v hw0 hω0 hw cv mass cf φ φ0 φ1 with low | more
  · exact low
  · exact residual Y U hY hU hU0 cu (fun t=>hu (r t)) w ω v hw0 hω0 hw cv mass cf more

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
