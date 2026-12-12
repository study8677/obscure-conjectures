import AWGNDegenerateThreeCanonical
import AWGNFourRayCrossReindex
import AWGNThreeSpanningWithoutInvertibility

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot basisVec)

set_option maxHeartbeats 800000 in
theorem physical_degenerate_three_opposite_after_reindex
    (x y : Nat→Fin 5→Fin (5+2)→R) (T : Nat→R) (K B : R)
    (w : Nat→Fin 5→R) (ω : Fin 5→R)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hw : ∀ t i,0<w t i ∧ w t i≤B)
    (hwL : ∀ i,RealConverges (fun t=>w t i) (ω i))
    (hhA : ∀ i : Fin 2,ω (degenerateFirst i)=0)
    (hhB : ω degenerateThird=0)
    (hfin : ∀ t r,w t (degenerateFinite r)=1)
    (hu : ∀ t i,dot (x t i) (x t i)=1 ∧ dot (y t i) (y t i)=1)
    (cap : ∀ t i j,i≠j→
      (T t*T t)*dot (x t i) (x t j)≤K ∧ (T t*T t)*dot (x t i) (y t j)≤K ∧
      (T t*T t)*dot (y t i) (x t j)≤K ∧ (T t*T t)*dot (y t i) (y t j)≤K)
    (v : Fin 5→Fin (5+2)→R)
    (hraw : ∀ i k,RealConverges (fun t=>pairCenter (x t i) (y t i) k) 0)
    (hv : ∀ i k,RealConverges (fun t=>w t i*scaledCenter (x t) (y t) (T t) i k) (v i k))
    (ha : ∀ j k,RealConverges (fun t=>physicalAxis (x t) (y t) j k) (basisVec (Fin.castAdd 2 j) k))
    (hnzA : ∀ i : Fin 2,∃ j,v (degenerateFirst i) j≠0)
    (hnzB : ∃ j,v degenerateThird j≠0)
    (p3 q3 : Fin 3→Fin 3) (hp3 : ∀ i,q3 (p3 i)=i) (hq3 : ∀ i,p3 (q3 i)=i)
    (hopA : PlanarAux.OppositePlanarRays
      (normalPoint (v (spanThreeIndex (p3 0)))) (normalPoint (v (spanThreeIndex (p3 1)))))
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      24-ε≤orderedTangentEnergy φ (T t*T t) (pairedSites (x t) (y t)) := by
  let p := appendIndexPermutation (g:=2) p3
  let q := appendIndexPermutation (g:=2) q3
  have hp : ∀ i,q (p i)=i := append_index_perm_inv _ _ hp3
  have hq : ∀ i,p (q i)=i := append_index_perm_inv _ _ hq3
  let u := appendIndexPermutation (g:=2) p
  let qv := appendIndexPermutation (g:=2) q
  have invu : ∀ i,qv (u i)=i := append_index_perm_inv _ _ hp
  have invv : ∀ i,u (qv i)=i := append_index_perm_inv _ _ hq
  let xs := fun t a l=>x t (p a) (u l)
  let ys := fun t a l=>y t (p a) (u l)
  let vs := fun a l=>v (p a) (u l)
  let X := fun t=>physicalAxis (xs t) (ys t)
  have dp (a b : Fin (5+2)→R) := dot_reindexed_coords a b u qv invu invv
  have hu' t a : dot (xs t a) (xs t a)=1 ∧ dot (ys t a) (ys t a)=1 := by
    simpa only [xs,ys,dp] using hu t (p a)
  have cap' t a b (ne : a≠b) :
      (T t*T t)*dot (xs t a) (xs t b)≤K ∧ (T t*T t)*dot (xs t a) (ys t b)≤K ∧
      (T t*T t)*dot (ys t a) (xs t b)≤K ∧ (T t*T t)*dot (ys t a) (ys t b)≤K := by
    have P := cap t (p a) (p b) (fun H=>ne ((hp a).symm.trans ((congrArg q H).trans (hp b))))
    simpa only [xs,ys,dp] using P
  have axis' a l : RealConverges (fun t=>X t a l) (basisVec (Fin.castAdd 2 a) l) := by
    have L := ha (p a) (u l)
    have ax : (basisVec (Fin.castAdd 2 (p a)) : Fin (5+2)→R) (u l)=basisVec (Fin.castAdd 2 a) l :=
      canonical_axis_under_reindex p q hp a l
    rwa [ax] at L
  have p3l (i : Fin 3) : p (spanThreeIndex i)=spanThreeIndex (p3 i) := by
    unfold p spanThreeIndex appendIndexPermutation
    rw [Fin.addCases_left]
  have pfr (i : Fin 2) : p (degenerateFinite i)=degenerateFinite i := by
    change p (Fin.natAdd 3 i)=Fin.natAdd 3 i
    unfold p appendIndexPermutation
    rw [Fin.addCases_right]
  have hω (i : Fin 3) : ω (spanThreeIndex i)=0 := by
    have E : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases E with E|E|E <;> subst i
    · exact hhA 0
    · exact hhA 1
    · exact hhB
  have vn (i : Fin 3) : ∃ j,v (spanThreeIndex i) j≠0 := by
    have E : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases E with E|E|E <;> subst i
    · exact hnzA 0
    · exact hnzA 1
    · exact hnzB
  have hhS (i : Fin 3) : ω (p (spanThreeIndex i))=0 := by rw [p3l];exact hω _
  have ns (i : Fin 3) : ∃ j,vs (spanThreeIndex i) j≠0 := by
    obtain ⟨j,hj⟩ := vn (p3 i)
    refine ⟨qv j,?_⟩
    change v (p (spanThreeIndex i)) (u (qv j))≠0
    rwa [p3l,invv]
  have hnA (i : Fin 2) : ∃ j,vs (degenerateFirst i) j≠0 := by
    have E : i=0 ∨ i=1 := by omega
    rcases E with E|E <;> subst i
    · exact ns 0
    · exact ns 1
  have hhaS (i : Fin 2) : ω (p (degenerateFirst i))=0 := by
    have E : i=0 ∨ i=1 := by omega
    rcases E with E|E <;> subst i
    · exact hhS 0
    · exact hhS 1
  have hop' : PlanarAux.OppositePlanarRays (normalPoint (vs 0)) (normalPoint (vs 1)) := by
    have H (i : Fin 5) : normalPoint (vs i)=normalPoint (v (p i)) :=
      normal_point_tail_invariant p _
    rw [H,H]
    change PlanarAux.OppositePlanarRays (normalPoint (v (p (spanThreeIndex 0))))
      (normalPoint (v (p (spanThreeIndex 1))))
    rwa [p3l,p3l]
  obtain ⟨N,hN⟩ := eventual_axis_independence_of_canonical_limit X axis'
  obtain ⟨J,hJ⟩ := normal_head_eventually_trivial X axis'
  let M := N+J
  let τ := fun t=>t+M
  have low := physical_degenerate_three_opposite_labels (fun t=>xs (τ t)) (fun t=>ys (τ t))
    (fun t=>T (τ t)) K B (fun t a=>w (τ t) (p a)) (fun a=>ω (p a))
    (divergence_after_common_tail _ hT M) (fun t=>ht (τ t)) hk
    (fun t a=>hw (τ t) (p a)) (fun a=>convergence_after_common_tail _ _ (hwL (p a)) M)
    hhaS (hhS 2) (fun t r=>by rw [pfr];exact hfin (τ t) r)
    (fun t=>hu' (τ t)) (fun t=>cap' (τ t)) vs
    (fun i j=>convergence_after_common_tail _ _ (hraw (p i) (u j)) M)
    (fun i j=>convergence_after_common_tail _ _ (hv (p i) (u j)) M)
    (fun i j=>convergence_after_common_tail _ _ (axis' i j) M)
    (fun t=>hN (τ t) (by dsimp [τ,M];omega))
    (fun t=>hJ (τ t) (by dsimp [τ,M];omega))
    hnA (ns 2) hop' φ hφ0 hφ1
  intro ε he
  obtain ⟨K₀,H⟩ := low ε he
  refine ⟨K₀+M,fun t ht=>?_⟩
  have P := H (t-M) (by omega)
  have eq : τ (t-M)=t := by dsimp [τ];omega
  rw [eq] at P
  have Eq := paired_energy_reindex (x t) (y t) φ (T t*T t) p q hp hq
  change orderedTangentEnergy φ (T t*T t) (pairedSites (xs t) (ys t))=
     orderedTangentEnergy φ (T t*T t) (pairedSites (x t) (y t)) at Eq
  rwa [Eq] at P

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
