import D21IndexedSingularInput
import D21InitialReachableRun
import D21OriginalFrameSetup
import D21EndRunEnergy
import AWGNIndexedCentroidProfiles

namespace AwgnD21.AllSingularSourceLower
open AwgnCompletion
open AwgnFieldProjection
open AwgnD21.IndexedSingularInput
open AwgnD21.AllOriginalFrames
open AwgnD21.OriginalNormalSetup
open AwgnD21.OriginalFrameSetup
open AwgnD21.OriginalProjectionFrame
open AwgnD21.OriginalAffineFrame
open AwgnD21.FlattenedFrame
open AwgnD21.ReachableRun
open AwgnD21.InitialReachableRun
open AwgnD21.EndRunEnergy
open AwgnD21.MovingChart
open AwgnD21.ActualNorm
open AwgnD21.ProjectionTailData
open AwgnD21.RealSubsequence
open AwgnD21.Subsequence
open AwgnD21.HarmonicTail
open AwgnD21.FrameLimits
open AwgnD21.MovingFrame (finite_tail)
open Lean.Grind.OrderedRing

local notation "R" => RatCompletion

private def reindexBlock {l e : Nat} {V : Nat → Fin (l+1) → Fin e → R}
    {V0 : Fin (l+1) → Fin e → R} (B : BlockFrame V V0)
    (τ : Nat → Nat) (hs : StrictSteps τ) : BlockFrame (fun t=>V (τ t)) V0 where
  W := fun t=>B.W (τ t)
  W0 := B.W0
  unit := fun t=>B.unit (τ t)
  orth := fun t=>B.orth (τ t)
  limit := fun j k=>(real_converges_iff_vanishes _ _).mpr
    (vanish_subseq τ hs ((real_converges_iff_vanishes _ _).mp (B.limit j k)))
  unit0 := B.unit0
  orth0 := B.orth0
  span := B.span
  signed := by
    obtain ⟨C,x,hc,T,hT⟩ := B.signed
    exact ⟨C,fun t=>x (τ t),hc,T,fun t ht=>hT (τ t) (Nat.le_trans ht (ge_id τ hs t))⟩

private theorem dot_scaled {e : Nat} (u v : Fin e → R) (T : R) :
    dot (fun k=>T*u k) (fun k=>T*v k)=(T*T)*dot u v := by
  unfold dot
  rw [←finSum_scale]
  congr 1
  funext k
  grind only

/-- Lower bound on a strict subsequence of an actual labelled code
whose full limiting origin partition is singular. No distribution
of pairs, triples, or heavy centroids is assumed. -/
theorem indexed_all_singular_subsequence_lower {m e k : Nat} (hk : 1≤k)
    (sites : m=(e+1)+k)
    (X : Nat → Fin m → Fin (e+1) → R) (T : Nat → R) (K : R)
    (esc : Escapes T) (K0 : 0≤K)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (V : Fin m → Fin (e+1) → R)
    (lim : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    {L : List (VectorBlock R (e+1))} {O : OriginData V L}
    (C : IndexedRank V O) (orig : O.flatten.Perm (List.finRange m))
    (orth : L.Pairwise orthogBlocks) (reg : C.regularBlocks=[])
    (φ : R→R) (φ0 : ∀ a,0≤φ a) (φ1 : ∀ a,1+a≤φ a) :
    ∃ σ,StrictSteps σ ∧ ∀ ε : R,0<ε→∃ A,∀ t,A≤t→
      4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy φ (T (σ t)*T (σ t)) (X (σ t)) := by
  classical
  let B := centroidBlocks C
  let label (j : Fin B.length) := B.get j
  let sizes := fun j=>(label j).n
  let rank := packedCount sizes
  let d := e+1-rank
  have siteFold : (B.flatMap (fun C=>List.ofFn C.ix)).Nodup :=
    (indexed_singular_sites C reg orig).symm.nodup (List.nodup_finRange _)
  have bnodup := centroid_families_nodup B siteFold
  have injective : Function.Injective label := fun _ _ h=>nodup_list_get_inj bnodup _ _ h
  have listed (i : Fin B.length) : label i∈B := List.get_mem _ _
  obtain ⟨rankLe,count⟩ := indexed_centroid_count C reg orig sites orth
  have dim : rank+d=e+1 := by dsimp [d]; change rank≤e+1 at rankLe; omega
  let A (j : Fin B.length) (t : Nat) := (label j).points X t
  let A0 (j : Fin B.length) : Fin (sizes j+1) → Fin (e+1) → R := fun i=>V ((label j).ix i)
  let q (j : Fin B.length) := (label j).q
  have cc (j : Fin B.length) := centroid_block_limit_data C (label j) (listed j)
  have apart (i j : Fin B.length) (ne : i≠j) :
      ∀ a b,dot (A0 i a) (A0 j b)=0 := by
    have h := List.pairwise_iff_getElem.mp (centroid_indexed_orthogonal C orth)
    rcases Fin.lt_or_lt_of_ne ne with e|e
    · exact h i.val j.val i.isLt j.isLt e
    · intro a b
      rw [dot_comm]
      exact h j.val i.val j.isLt i.isLt e b a
  obtain ⟨σ,τ,F,N,N0,hs,ht,hστ,ind,axisLimit,chartLimit,un,ort,wo,moving⟩ :=
    original_normal_setup (k:=d) sizes dim A A0 q
      (fun j i k=>lim ((label j).ix i) k) (fun j i=>((cc j).1 i).1)
      (fun j=>(cc j).2.1) (fun j=>(cc j).2.2.1) (fun j=>(cc j).2.2.2) apart
  let ζ := fun t=>σ (τ t)
  let W0 := flattenLimit F
  let FF (j : Fin B.length) := reindexBlock (F j) τ ht
  let A' (j : Fin B.length) (t : Nat) := (label j).points (fun t=>X (ζ t)) t
  let U := fun t=>T (ζ t)
  have eu : Escapes U := escapes_subseq ζ hστ esc
  have wfaxes : ∀ i j,RealConverges (fun t=>flattenAxes FF t i j) (W0 i j) := axisLimit
  have indTail : ∃ T,∀ t,T≤t→CoordinateIndependent (flattenAxes FF t) :=
    moving_independent_eventually (flattenAxes FF) W0 ind wfaxes
  have hlim (j : Fin B.length) (i : Fin (sizes j+1)) (a : Fin (e+1)) :
      RealConverges (fun t=>A' j t i a) (A0 j i a) :=
    (real_converges_iff_vanishes _ _).mpr
      (vanish_subseq ζ hστ ((real_converges_iff_vanishes _ _).mp (lim ((label j).ix i) a)))
  have rawcap : ∃ U₀,∀ t,U₀≤t→∀ i j,i≠j→∀ a b,
      (U t*U t)*dot (A' i t a) (A' j t b)≤K := by
    refine ⟨0,fun t _ i j ne a b=>?_⟩
    have nd : (label i).ix a≠(label j).ix b :=
      two_centroid_blocks_disjoint B siteFold (label i) (label j)
        (listed i) (listed j) (fun h=>ne (injective h)) a b
    exact cap (ζ t) _ _ nd
  obtain ⟨P,pr,pa,_,pm,pd,ps,_⟩ := setup_original_frame sizes A' A0 q FF U K K0 eu hlim
    (fun j i=>((cc j).1 i).1) (fun j=>(cc j).2.1) (fun j=>(cc j).2.2.1)
    (fun j=>(cc j).2.2.2) indTail rawcap
  have law : SourceLaws P N W0 N0 := by
    refine ⟨?_,chartLimit,?_,?_⟩
    · rw [pa]; exact wfaxes
    · rw [ps]; exact escaping_inverse_vanishes eu
    · refine ⟨0,fun t _=>⟨fun j=>?_,fun j=>?_⟩⟩
      · rw [pd]; exact ite_eq_left rfl
      · rw [pm,pr]
        dsimp [sourceProfile]
        grind
  have mov : ∃ T,∀ t,T≤t→(∀ j,dot (N t j) (N t j)=1) ∧
      (∀ i j,i≠j→dot (N t i) (N t j)=0) ∧
      ∀ i j,dot (P.axes t i) (N t j)=0 := by
    refine ⟨0,fun t _=>⟨(moving t).1,(moving t).2.1,fun i j=>?_⟩⟩
    rw [pa]
    exact (moving t).2.2.1 i j
  obtain ⟨run⟩ := run_from_source P N W0 N0 dim ind count law un ort wo mov
  let X' := fun t=>X (ζ t)
  let w := fun (B : CentroidBlock m) t=>B.weight X' t
  have mass (B : CentroidBlock m) (_ : B∈centroidBlocks C) (t : Nat) : finSum (w B t)=1 :=
    (moving_affine_centroid_weights (B.points X') t).1
  have hw (j : Fin B.length) :=
    affine_weight_floor (A' j) (A0 j) (q j) (hlim j) (fun a=>((cc j).1 a).1)
      (cc j).2.1 (cc j).2.2.1 (cc j).2.2.2
  have nonneg (j : Fin B.length) : ∃ N,∀ t,N≤t→∀ a,0≤w (label j) t a := by
    obtain ⟨v,v0,N,hN⟩ := (hw j).2.2
    refine ⟨N,fun t ht a=>?_⟩
    have e := hN t ht a
    change v≤w (label j) t a at e
    grind
  have limHalf (j : Fin B.length) (a : Fin (sizes j+1)) : 0≤q j a ∧ q j a≤1/2 := by
    have x := (cc j).1 a
    change 0<q j a ∧ 2*q j a≤1 at x
    constructor <;> grind
  have weights : ∀ η : R,0<η→∃ T,∀ t,T≤t→
      (∀ D∈B,∀ a,0≤w D t a) ∧ (∀ D∈B,∀ E∈B,∀ a b,w D t a*w E t b≤1/4+η) := by
    intro η ep
    obtain ⟨N,hN⟩ := finite_tail _ nonneg
    obtain ⟨Q,hQ⟩ := finite_tail _ (fun i=>finite_tail _ (fun j=>
      weights_product_quarter (w (label i)) (w (label j)) (q i) (q j) (limHalf i) (limHalf j)
        (hw i).1 (hw j).1 η ep))
    refine ⟨max N Q,fun t ht=>⟨?_,?_⟩⟩
    · intro D hd a
      obtain ⟨j,rfl⟩ := List.get_of_mem hd
      exact hN t (by omega) j a
    · intro D hd E he a b
      obtain ⟨i,rfl⟩ := List.get_of_mem hd
      obtain ⟨j,rfl⟩ := List.get_of_mem he
      exact hQ t (by omega) i j a b
  have pairs (t : Nat) (i j : Fin B.length) : dot (P.raw t i) (P.raw t j)=(U t*U t)*dot
      (coordinates (fun a=>X' t ((label i).ix a)) (w (label i) t))
      (coordinates (fun a=>X' t ((label j).ix a)) (w (label j) t)) := by
    rw [pr]
    have cen (i : Fin B.length) : coordinates (fun a=>X' t ((label i).ix a)) (w (label i) t)=
        movingAffineCentroid (A' i) t := (moving_affine_centroid_weights (A' i) t).2
    rw [cen,cen]
    exact dot_scaled _ _ _
  have result := end_run_tangent_lower hk run dim ind un ort wo B siteFold label injective listed
    X' U w mass weights pairs φ φ0 φ1
  exact ⟨fun t=>ζ (run.σ t),compose ζ run.σ hστ run.strict,result⟩

end AwgnD21.AllSingularSourceLower
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name, info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local assumption: {name}"
      for ax in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected dependency {ax} in {name}"
      n := n + 1
  logInfo m!"audited {n} local declarations"
