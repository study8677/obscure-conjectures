import AWGNFourRayCensusFromProfiles
import AWGNSixthHeavyComponentCensus
import AWGNActualFourHeavyUnitGeometry

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm Walk codeGram VectorBlock OriginData IndexedRank orthogBlocks ConnectedUnitBlock countSites gathered CoordinateIndependent)
open AwgnFieldToolkit (mul_pos mul_nonneg le_of_lt)

set_option maxHeartbeats 1400000 in
theorem nonacute_unit_index_from_profiles_seven {h : Nat}
    (X : Fin h→Fin 7→R) (pos : ∀ i,0<dot (X i) (X i))
    (off : ∀ i j,i≠j→dot (X i) (X j)≤0)
    :
    ∃ u : Fin h→R, (∀ i,0<u i) ∧
    ∃ (L : List (VectorBlock R 7)) (O : OriginData (fun i j=>X i j/u i) L)
      (_C : IndexedRank (fun i j=>X i j/u i) O),
      O.flatten.Perm (List.finRange h) ∧
      (∀ B∈L,ConnectedUnitBlock B) ∧ L.Pairwise orthogBlocks ∧ (∀ i,dot (fun j=>X i j/u i) (fun j=>X i j/u i)=1) ∧
      ∀ i j,i≠j→dot (fun l=>X i l/u i) (fun l=>X j l/u j)≤0 := by
  have norm i : ∃ u:R,0<u ∧ u*u=dot (X i) (X i) := by
    obtain ⟨u,u0,eu⟩ := nonnegative_real_is_square (dot (X i) (X i)) (AwgnFieldToolkit.le_of_lt (pos i))
    refine ⟨u,?_,eu⟩
    by_cases E : 0<u
    · exact E
    · have Q : u=0 := by grind only
      rw [Q] at eu
      have J := pos i
      grind only
  let u := fun i=>Classical.choose (norm i)
  have up i : 0<u i := (Classical.choose_spec (norm i)).1
  have ue i : u i*u i=dot (X i) (X i) := (Classical.choose_spec (norm i)).2
  let Y := fun i j=>X i j/u i
  have sc i : (fun j=>u i*Y i j)=X i := by
    funext j
    have J := AwgnFieldToolkit.div_mul_cancel (a:=X i j) (show u i≠0 by have P:=up i;grind only)
    dsimp [Y]
    grind only
  have dots i j : dot (X i) (X j)=(u i*u j)*dot (Y i) (Y j) := by
    rw [←sc i,←sc j,dot_scale_left_real,dot_scale_right_real]
    grind only
  have unit i : dot (Y i) (Y i)=1 := by
    have E := (ue i).trans (dots i i)
    have U := mul_pos (up i) (up i)
    by_cases a : dot (Y i) (Y i)=1
    · exact a
    · by_cases b : 0<dot (Y i) (Y i)-1
      · have N := mul_pos U b
        grind only
      · have N := mul_pos U (show 0<1-dot (Y i) (Y i) by grind only)
        grind only
  have nonac i j (ij : i≠j) : dot (Y i) (Y j)≤0 := by
    have P := off i j ij
    rw [dots] at P
    by_cases h : dot (Y i) (Y j)≤0
    · exact h
    · have X := mul_pos (mul_pos (up i) (up j)) (show 0<dot (Y i) (Y j) by grind only)
      grind only
  obtain ⟨L,hL,conn,orth,block⟩ := AwgnFieldProjection.partition_neg_components Y unit nonac
    (List.finRange h) (List.nodup_finRange h) (fun _ j _ _=>List.mem_finRange j)
  have len : countSites L=h := by simpa only [List.length_finRange] using hL
  obtain ⟨O⟩ := AwgnFieldProjection.origin_data_exists Y L (fun B bm=>by
    obtain ⟨ix,_,eq⟩ := block B bm
    exact ⟨ix,eq⟩)
  have full := AwgnFieldProjection.full_index_list_perm O.flatten
    ((AwgnFieldProjection.origin_flatten_length O).trans len)
    (AwgnFieldProjection.origin_flatten_nodup O unit conn orth)
  obtain ⟨C⟩ := AwgnFieldProjection.rank_origins_exists O conn
  exact ⟨u,up,L,O,C,full,conn,orth,unit,nonac⟩

set_option maxHeartbeats 1500000 in
theorem actual_heavy_unit_geometry_seven {m n h : Nat}
    {V : Fin m→Fin (n+7)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (hKept : countSites C.keptBlocks=n)
    (X : Nat→Fin m→Fin (n+7)→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (T : Nat→R) (hT : DivergesPositively T) (ht : ∀ t,0<T t)
    (K : R) (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+7)→R)
    (h0 : ∀ t B,0≤w t B)
    (hw : ∀ B∈centroidBlocks C,RealConverges (fun t=>w t B) (ω B))
    (hv : ∀ B∈centroidBlocks C,∀ j,RealConverges (fun t=>w t B*T t*B.center X t j) (v B j))
    (mass : ∀ B∈centroidBlocks C,ω B+coordSize (v B)=1)
    (HH : List (CentroidBlock m)) (Hn : HH.Nodup)
    (HS : HH⊆centroidBlocks C) (hz : ∀ B∈HH,ω B=0)
    (hlen : HH.length=h) :
    let A : Fin h→CentroidBlock m := fun i=>HH.get (Fin.cast hlen.symm i)
    ∃ y : Fin h→Fin 7→R, (∀ i j,dot (v (A i)) (v (A j))=dot (y i) (y j)) ∧
    ∃ u : Fin h→R, (∀ i,0<u i) ∧
    (∀ i,dot (fun j=>y i j/u i) (fun j=>y i j/u i)=1) ∧
    (∀ i j,i≠j→dot (fun l=>y i l/u i) (fun l=>y j l/u j)≤0) ∧
    ∃ (L₀ : List (VectorBlock R 7)) (O₀ : OriginData (fun i j=>y i j/u i) L₀)
      (_C₀ : IndexedRank (fun i j=>y i j/u i) O₀),
      O₀.flatten.Perm (List.finRange h) ∧
      (∀ B∈L₀,ConnectedUnitBlock B) ∧ L₀.Pairwise orthogBlocks := by
  classical
  intro A
  let va := fun i=>v (A i)
  have az i : A i∈HH := HH.get_mem _
  have am i : A i∈centroidBlocks C := HS (az i)
  have ai (i j : Fin h) (h : A i=A j) : i=j := by
    have e := nodup_list_get_inj Hn _ _ h
    exact Fin.ext (congrArg (fun i : Fin HH.length=>i.val) e)
  have a0 i : ω (A i)=0 := hz _ (az i)
  have mA i : coordSize (va i)=1 := by
    have h := mass _ (am i)
    rwa [a0,AwgnFieldToolkit.zero_add] at h
  have sites := singular_only_centroid_sites_nodup C reg hfull
  have nn := all_singular_normalized_centroid_profile_is_normal C hfull reg sites
    X hX T hT ht K cap w ω h0 hw v hv
  have px := all_singular_mixed_centroid_cross_nonpositive C hfull reg ho X hX T K cap w ω v h0 hw hv
  have J := AwgnFieldProjection.independent_gathered C.keptBlocks C.kept_summary.2.2.1 (C.kept_orthogonal ho)
  let G := fun i : Fin n=>gathered C.keptBlocks (Fin.cast hKept.symm i)
  obtain ⟨Q,hQ⟩ := independent_rows_normal_is_fixed_tail G (independent_rows_cast hKept.symm _ J)
  have H0 i j : Q.run (va i) (Fin.castAdd 7 j)=0 := by
    apply hQ (va i) _ j
    intro q
    dsimp [G]
    rw [C.keptOrigins.orderedIx_gathered]
    exact nn _ (am i) _
  let y := fun i (j : Fin 7)=>Q.run (va i) (Fin.natAdd n j)
  have ds i j : dot (va i) (va j)=dot (y i) (y j) := by
    have q := Q.dot_preserve (va i) (va j)
    rw [←q]
    unfold dot
    rw [AwgnFieldProjection.finSum_partition (m:=n) (k:=7)]
    have E : (fun l : Fin n=>Q.run (va i) (Fin.castAdd 7 l)*Q.run (va j) (Fin.castAdd 7 l))=fun _=>0 := by
      funext l;rw [H0 i l,AwgnFieldToolkit.zero_mul]
    rw [E,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.zero_add]
  obtain ⟨u,up,L₀,O₀,C₀,full,conn,orth,unit,nonac⟩ := nonacute_unit_index_from_profiles_seven y
    (fun i=>by rw [←ds];exact centroid_heavy_self_positive _ (mA i))
    (fun i j ij=>by rw [←ds];exact px _ (am i) _ (am j) (fun e=>ij (ai i j e)) (a0 i))
  exact ⟨y,ds,u,up,unit,nonac,L₀,O₀,C₀,full,conn,orth⟩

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
