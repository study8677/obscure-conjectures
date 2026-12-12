import AWGNIndependentHeavyWeightedGeneral
import AWGNWeightedFourteenthCompactReduction

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot IndexedRank OriginData orthogBlocks countSites gathered CoordinateIndependent finSum)

set_option maxHeartbeats 1400000 in
theorem weighted_fourteenth_independent_or_dependent_dispatch {m a k : Nat} (hk : 1≤k)
    {V : Fin m→Fin (a+7)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (hKept : countSites C.keptBlocks=a)
    (X : Nat→Fin m→Fin (a+7)→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (T : Nat→R) (hT : DivergesPositively T) (ht : ∀ t,0<T t)
    (K : R) (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (a+7)→R)
    (h0 : ∀ t B,0≤w t B)
    (hw : ∀ B∈centroidBlocks C,RealConverges (fun t=>w t B) (ω B))
    (hv : ∀ B∈centroidBlocks C,∀ j,RealConverges (fun t=>w t B*T t*B.center X t j) (v B j))
    (φ : R→R) (φ0 : ∀ u,0≤φ u) (φ1 : ∀ u,1+u≤φ u)
    (res : WeightedFourteenthHeavyResidual (centroidBlocks C) k ω) :
    (∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy φ (T t*T t) (X t)) ∨
    ∃ H F : List (CentroidBlock m), H.Nodup ∧ F.Nodup ∧ H⊆centroidBlocks C ∧ F⊆centroidBlocks C ∧
      (∀ B∈H,ω B=0) ∧ (∀ B∈F,0<ω B) ∧ H.length+F.length=k+7 ∧
      2≤H.length ∧ H.length≤14 ∧ ¬CoordinateIndependent (fun i : Fin H.length=>v (H.get i)) := by
  classical
  obtain ⟨H,F,Hn,Fn,HS,FS,hz,fp,lens,hmin,hmax⟩ := res
  by_cases A : CoordinateIndependent (fun i : Fin H.length=>v (H.get i))
  · left
    have sites := singular_only_centroid_sites_nodup C reg hfull
    have nn := all_singular_normalized_centroid_profile_is_normal C hfull reg sites
      X hX T hT ht K cap w ω h0 hw v hv
    have J := AwgnFieldProjection.independent_gathered C.keptBlocks C.kept_summary.2.2.1
      (C.kept_orthogonal ho)
    let G := fun i : Fin a=>gathered C.keptBlocks (Fin.cast hKept.symm i)
    obtain ⟨Q,hQ⟩ := independent_rows_normal_is_fixed_tail G (independent_rows_cast hKept.symm _ J)
    have qzero i (im : i∈centroidBlocks C) l : Q.run (v i) (Fin.castAdd 7 l)=0 := by
      apply hQ (v i) _ l
      intro j
      dsimp [G]
      rw [C.keptOrigins.orderedIx_gathered]
      exact nn i im _
    let Qv := fun i : Fin H.length=>Q.run (v (H.get i))
    let W := fun (i : Fin H.length) (j : Fin 7)=>Qv i (Fin.natAdd a j)
    have regW : CoordinateIndependent W := by
      have P := fixed_map_preserves_frame_independence Q _ A
      intro c hc i
      apply P c _ i
      intro j
      refine Fin.addCases (fun l=>?_) (fun l=>hc l) j
      have E : (fun t=>c t*Qv t (Fin.castAdd 7 l))=fun _=>0 := by
        funext t
        unfold Qv
        rw [qzero _ (HS (H.get_mem t)),AwgnFieldToolkit.mul_zero]
      change finSum (fun t=>c t*Qv t (Fin.castAdd 7 l))=0
      rw [E,AwgnFieldProjection.finSum_zero]
    have cnt := AwgnFieldProjection.ambient_dimension_bound W regW
    have call (h : Nat) (hh : H.length=h) :
        ∃ A : Fin h→CentroidBlock m,(∀ i,A i∈centroidBlocks C) ∧ (∀ i,ω (A i)=0) ∧
         (∀ i j,A i=A j→i=j) ∧ CoordinateIndependent (fun i=>v (A i)) := by
      let A' : Fin h→CentroidBlock m := fun i=>H.get (Fin.cast hh.symm i)
      have am i : A' i∈H := H.get_mem _
      refine ⟨A',fun i=>HS (am i),fun i=>hz _ (am i),?_,independent_rows_cast hh.symm _ A⟩
      intro i j eq
      have E := nodup_list_get_inj Hn _ _ eq
      exact Fin.ext (congrArg (fun i : Fin H.length=>i.val) E)
    have shape : H.length=2 ∨ H.length=3 ∨ H.length=4 ∨ H.length=5 ∨ H.length=6 ∨ H.length=7 := by omega
    rcases shape with H2|H3|H4|H5|H6|H7
    · obtain ⟨B,bm,bz,bi,bind⟩ := call 2 H2
      exact all_singular_independent_heavy_weighted_general (h:=2) (d:=5) hk C hfull reg ho hKept
        X hX T hT ht K cap w ω v h0 hw hv B bm bz bi bind F Fn (by omega) FS fp φ φ0 φ1
    · obtain ⟨B,bm,bz,bi,bind⟩ := call 3 H3
      exact all_singular_independent_heavy_weighted_general (h:=3) (d:=4) hk C hfull reg ho hKept
        X hX T hT ht K cap w ω v h0 hw hv B bm bz bi bind F Fn (by omega) FS fp φ φ0 φ1
    · obtain ⟨B,bm,bz,bi,bind⟩ := call 4 H4
      exact all_singular_independent_heavy_weighted_general (h:=4) (d:=3) hk C hfull reg ho hKept
        X hX T hT ht K cap w ω v h0 hw hv B bm bz bi bind F Fn (by omega) FS fp φ φ0 φ1
    · obtain ⟨B,bm,bz,bi,bind⟩ := call 5 H5
      exact all_singular_independent_heavy_weighted_general (h:=5) (d:=2) hk C hfull reg ho hKept
        X hX T hT ht K cap w ω v h0 hw hv B bm bz bi bind F Fn (by omega) FS fp φ φ0 φ1
    · obtain ⟨B,bm,bz,bi,bind⟩ := call 6 H6
      exact all_singular_independent_heavy_weighted_general (h:=6) (d:=1) hk C hfull reg ho hKept
        X hX T hT ht K cap w ω v h0 hw hv B bm bz bi bind F Fn (by omega) FS fp φ φ0 φ1
    · obtain ⟨B,bm,bz,bi,bind⟩ := call 7 H7
      exact all_singular_independent_heavy_weighted_general (h:=7) (d:=0) hk C hfull reg ho hKept
        X hX T hT ht K cap w ω v h0 hw hv B bm bz bi bind F Fn (by omega) FS fp φ φ0 φ1
  · exact Or.inr ⟨H,F,Hn,Fn,HS,FS,hz,fp,lens,hmin,hmax,A⟩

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
