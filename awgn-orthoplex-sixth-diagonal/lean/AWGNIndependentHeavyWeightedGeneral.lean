import AWGNWeightedHeavyCount
import AWGNAllSingularBoundedGeneral
import AWGNWeightedFiniteSides
import AWGNIndependentPolarProjection

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum IndexedRank OriginData orthogBlocks
  countSites gathered CoordinateIndependent)

/-- The weighted independent-heavy branch closes at the required lower
bound when all other scaled centroids converge after unnormalizing. -/
theorem all_singular_independent_heavy_weighted_general {m a k d h : Nat} (hk : 1≤k)
    {V : Fin m→Fin (a+(d+h))→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (hKept : countSites C.keptBlocks=a)
    (X : Nat→Fin m→Fin (a+(d+h))→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (T : Nat→R) (hT : DivergesPositively T) (ht : ∀ t,0<T t)
    (K : R) (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (a+(d+h))→R)
    (h0 : ∀ t B,0≤w t B)
    (hw : ∀ B∈centroidBlocks C,RealConverges (fun t=>w t B) (ω B))
    (hv : ∀ B∈centroidBlocks C,∀ j,RealConverges (fun t=>w t B*T t*B.center X t j) (v B j))
    (A : Fin h→CentroidBlock m) (Am : ∀ i,A i∈centroidBlocks C)
    (Az : ∀ i,ω (A i)=0) (Ai : ∀ i j,A i=A j→i=j)
    (Aind : CoordinateIndependent (fun i=>v (A i)))
    (F : List (CentroidBlock m)) (Fn : F.Nodup) (Fl : F.length=k+d)
    (Fsub : F⊆centroidBlocks C) (Fp : ∀ B∈F,0<ω B)
    (φ : R→R) (φ0 : ∀ u,0≤φ u) (φ1 : ∀ u,1+u≤φ u) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  have H := AwgnFieldProjection.independent_gathered C.keptBlocks C.kept_summary.2.2.1
    (C.kept_orthogonal ho)
  let G := fun i : Fin a=>gathered C.keptBlocks (Fin.cast hKept.symm i)
  obtain ⟨Q,hQ⟩ := independent_rows_normal_is_fixed_tail G (independent_rows_cast hKept.symm _ H)
  have sites := singular_only_centroid_sites_nodup C reg hfull
  have normal := all_singular_normalized_centroid_profile_is_normal C hfull reg sites
    X hX T hT ht K cap w ω h0 hw v hv
  have px := all_singular_mixed_centroid_cross_nonpositive C hfull reg ho X hX T K cap w ω v h0 hw hv
  let u := fun (B : CentroidBlock m) j=>v B j/ω B
  let Y := fun t i=>Q.run (X t i)
  let W := fun (B : CentroidBlock m) t=>B.weight X t
  have un B (Bm : B∈F) j : RealConverges (fun t=>T t*B.center X t j) (u B j) := by
    apply recovery_limit_when_weight_positive _ _ _ _ (Fp B Bm) (hw B (Fsub Bm))
    have J := hv B (Fsub Bm) j
    have E : (fun t=>w t B*T t*B.center X t j)=(fun t=>w t B*(T t*B.center X t j)) := by funext t;grind
    rwa [E] at J
  have hz B (Bm : B∈F) i : Q.run (u B) (Fin.castAdd (d+h) i)=0 := by
    apply hQ (u B) _ i
    intro j
    dsimp [G]
    rw [C.keptOrigins.orderedIx_gathered]
    have E : u B=fun l=>(1/ω B)*v B l := by
      funext l
      dsimp [u]
      grind
    rw [E,dot_scale_left_real,normal B (Fsub Bm),AwgnFieldToolkit.mul_zero]
  have heavyHead (D : CentroidBlock m) (Dm : D∈centroidBlocks C) i : Q.run (v D) (Fin.castAdd (d+h) i)=0 := by
    apply hQ (v D) _ i
    intro j
    dsimp [G]
    rw [C.keptOrigins.orderedIx_gathered]
    exact normal D Dm _
  have lim B (Bm : B∈F) j :
      RealConverges (fun t=>T t*coordinates (fun i=>Y t (B.ix i)) (W B t) j) (Q.run (u B) j) := by
    have H := Q.preserves_limits _ _ (un B Bm) j
    have E t : Q.run (fun j=>T t*B.center X t j)=
        fun j=>T t*coordinates (fun i=>Y t (B.ix i)) (W B t) j := by
      rw [fixed_orthogonal_map_scale]
      have J : B.center X t=coordinates (fun i=>X t (B.ix i)) (W B t) :=
        (moving_affine_centroid_weights (B.points X) t).2.symm
      rw [J,fixed_orthogonal_map_coordinates]
    simpa only [E] using H
  let z := fun B (i : Fin (d+h))=>Q.run (u B) (Fin.natAdd a i)
  let htail := fun (D : CentroidBlock m) (i : Fin (d+h))=>Q.run (v D) (Fin.natAdd a i)
  have tailDot (x y : Fin (a+(d+h))→R) (head : ∀ i : Fin a,x (Fin.castAdd (d+h) i)=0) :
      dot x y=dot (fun i : Fin (d+h)=>x (Fin.natAdd a i)) (fun i : Fin (d+h)=>y (Fin.natAdd a i)) := by
    unfold dot
    rw [AwgnFieldProjection.finSum_partition (m:=a) (k:=d+h)]
    have E : (fun i : Fin a=>x (Fin.castAdd (d+h) i)*y (Fin.castAdd (d+h) i))=fun _=>0 := by
      funext i;rw [head,AwgnFieldToolkit.zero_mul]
    rw [E,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.zero_add]
  have eqDot D (dm : D∈centroidBlocks C) E : dot (htail D) (htail E)=dot (v D) (v E) := by
    have h := tailDot _ (Q.run (v E)) (heavyHead D dm)
    rw [Q.dot_preserve] at h
    exact h.symm
  have polar D (dm : D∈centroidBlocks C) (dz : ω D=0) E (Em : E∈F) : dot (htail D) (z E)≤0 := by
    have ne : D≠E := by
      intro Q
      have H := Fp E Em
      rw [←Q,dz] at H
      grind only
    have P := px D dm E (Fsub Em) ne dz
    have H := tailDot (Q.run (v D)) (Q.run (u E)) (heavyHead D dm)
    rw [Q.dot_preserve] at H
    change dot (v D) (u E)=dot (htail D) (z E) at H
    rw [←H]
    have I : u E=fun l=>(1/ω E)*v E l := by funext l;dsimp [u];grind only
    rw [I,dot_scale_right_real]
    have J := AwgnFieldToolkit.mul_le_mul_of_nonneg_left P
      (AwgnFieldToolkit.le_of_lt (inverse_positive_of_positive _ (Fp E Em)))
    rwa [AwgnFieldToolkit.mul_zero] at J
  let nh := fun (D : CentroidBlock m) (j : Fin (d+h))=>(-1:R)*htail D j
  have neg2 D E : dot (nh D) (nh E)=dot (htail D) (htail E) := by
    unfold nh
    rw [dot_scale_left_real,dot_scale_right_real]
    grind only
  have sgn D (dm : D∈centroidBlocks C) (dz : ω D=0) E (em : E∈F) : 0≤dot (nh D) (z E) := by
    have H := polar D dm dz E em
    unfold nh
    rw [dot_scale_left_real]
    grind only
  have nind : CoordinateIndependent (fun i=>nh (A i)) := by
    have P := fixed_map_preserves_frame_independence Q _ Aind
    intro c hc i
    let u := fun j=>(-1:R)*c j
    have U j : finSum (fun t=>u t*Q.run (v (A t)) j)=0 := by
      refine Fin.addCases (fun l=>?_) (fun l=>?_) j
      · have E : (fun t=>u t*Q.run (v (A t)) (Fin.castAdd (d+h) l))=fun _=>0 := by
          funext t
          rw [heavyHead _ (Am t),AwgnFieldToolkit.mul_zero]
        rw [E,AwgnFieldProjection.finSum_zero]
      · have E : (fun t=>u t*Q.run (v (A t)) (Fin.natAdd a l))=(fun t=>c t*nh (A t) l) := by
          funext t
          dsimp [u,nh,htail]
          grind only
        rw [E]
        exact hc l
    have e := P u U i
    dsimp [u] at e
    grind only
  obtain ⟨g,hg⟩ := independent_polar_projection_dot_le z F (fun i=>nh (A i)) nind
    (fun i j ij=>by rw [neg2,eqDot _ (Am i)];exact px _ (Am i) _ (Am j) (fun e=>ij (Ai i j e)) (Az i))
    (fun i j jm=>sgn (A i) (Am i) (Az i) j jm)
  obtain ⟨P,c,dup,ne,mem,good⟩ := all_dimensions_pair_selector g F Fn
  have c' : (k+2-2)*(k+2-3)≤2*P.length := by
    rw [Fl,Nat.add_sub_cancel] at c
    simpa only [Nat.add_sub_cancel,show k+2-3=k-1 by omega] using c
  have nP := fourth_count_real k P.length hk c'
  have sums : 0≤realListSum P (fun e=>dot (Q.run (u e.1)) (Q.run (u e.2))) :=
    AwgnFieldToolkit.le_trans good (real_list_sum_mono P _ _ (fun e em=>by
      have A := hg _ (mem e em).1 _ (mem e em).2
      have B := tailDot (Q.run (u e.1)) (Q.run (u e.2)) (hz _ (mem e em).1)
      change dot _ _=dot (z e.1) (z e.2) at B
      rwa [←B] at A))
  intro ε he
  obtain ⟨N,H⟩ := weighted_selected_convergent_block_lower hk Y T (centroidBlocks C) sites W
    (fun B _ t=>(moving_affine_centroid_weights (B.points X) t).1)
    (all_singular_centroid_weight_bounds C reg X hX ho) (fun B=>Q.run (u B)) P nP dup
    (fun e em=>⟨Fsub (mem e em).1,Fsub (mem e em).2,ne e em⟩) sums
    (fun B _ H=>by
      obtain ⟨e,em,A|A⟩ := H
      · exact lim B (A.symm ▸ (mem e em).1)
      · exact lim B (A.symm ▸ (mem e em).2))
    φ φ0 φ1 ε he
  refine ⟨N,fun t ht=>?_⟩
  have J := H t ht
  change _≤orderedTangentEnergy φ (T t*T t) (fun i=>Q.run (X t i)) at J
  rwa [fixed_orthogonal_map_energy] at J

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
