import AWGNFourRayUnitCensus
import AWGNSixthConnectedFourDispatch

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot IndexedRank OriginData orthogBlocks countSites gathered Walk codeGram
  VectorBlock ConnectedUnitBlock)

set_option maxHeartbeats 1500000 in
theorem actual_four_heavy_unit_geometry {m n : Nat}
    {V : Fin m→Fin (n+3)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (hKept : countSites C.keptBlocks=n)
    (X : Nat→Fin m→Fin (n+3)→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (T : Nat→R) (hT : DivergesPositively T) (ht : ∀ t,0<T t)
    (K : R) (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+3)→R)
    (h0 : ∀ t B,0≤w t B)
    (hw : ∀ B∈centroidBlocks C,RealConverges (fun t=>w t B) (ω B))
    (hv : ∀ B∈centroidBlocks C,∀ j,RealConverges (fun t=>w t B*T t*B.center X t j) (v B j))
    (mass : ∀ B∈centroidBlocks C,ω B+coordSize (v B)=1)
    (HH : List (CentroidBlock m)) (Hn : HH.Nodup)
    (HS : HH⊆centroidBlocks C) (hz : ∀ B∈HH,ω B=0)
    (four : HH.length=4) (disc : ¬HeavyConnected v HH) :
    let A : Fin 4→CentroidBlock m := fun i=>HH.get (Fin.cast four.symm i)
    ∃ y : Fin 4→Fin 3→R, (∀ i j,dot (v (A i)) (v (A j))=dot (y i) (y j)) ∧
    ∃ u : Fin 4→R, (∀ i,0<u i) ∧
    (∀ i,dot (fun j=>y i j/u i) (fun j=>y i j/u i)=1) ∧
    (∀ i j,i≠j→dot (fun l=>y i l/u i) (fun l=>y j l/u j)≤0) ∧
    ∃ (L₀ : List (VectorBlock R 3)) (O₀ : OriginData (fun i j=>y i j/u i) L₀)
      (C₀ : IndexedRank (fun i j=>y i j/u i) O₀),
      O₀.flatten.Perm (List.finRange 4) ∧
      (∀ B∈L₀,ConnectedUnitBlock B) ∧ L₀.Pairwise orthogBlocks ∧ FourRayRankTypes C₀ := by
  classical
  intro A
  let va := fun i=>v (A i)
  have az i : A i∈HH := HH.get_mem _
  have am i : A i∈centroidBlocks C := HS (az i)
  have ai (i j : Fin 4) (h : A i=A j) : i=j := by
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
  have H0 i j : Q.run (va i) (Fin.castAdd 3 j)=0 := by
    apply hQ (va i) _ j
    intro q
    dsimp [G]
    rw [C.keptOrigins.orderedIx_gathered]
    exact nn _ (am i) _
  let y := fun i (j : Fin 3)=>Q.run (va i) (Fin.natAdd n j)
  have ds i j : dot (va i) (va j)=dot (y i) (y j) := by
    have q := Q.dot_preserve (va i) (va j)
    rw [←q]
    unfold dot
    rw [AwgnFieldProjection.finSum_partition (m:=n) (k:=3)]
    have E : (fun l : Fin n=>Q.run (va i) (Fin.castAdd 3 l)*Q.run (va j) (Fin.castAdd 3 l))=fun _=>0 := by
      funext l;rw [H0 i l,AwgnFieldToolkit.zero_mul]
    rw [E,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.zero_add]
  have dis : ¬(∀ i j,Walk (codeGram y) i j) := by
    intro con
    apply disc
    let f := fun i : Fin 4=>Fin.cast four.symm i
    have mapped i j (h : Walk (codeGram y) i j) :
        Walk (codeGram (fun a : Fin HH.length=>v (HH.get a))) (f i) (f j) := by
      induction h with
      | zero => exact Walk.zero
      | @step u r W ne edge ih =>
        apply Walk.step ih
        · intro e
          exact ne (Fin.ext (congrArg (fun x : Fin HH.length=>x.val) e))
        · change dot (va u) (va r)<0
          rwa [ds]
    intro i j
    exact mapped (Fin.cast four i) (Fin.cast four j) (con _ _)
  exact ⟨y,ds,four_ray_unit_census_from_profiles y
    (fun i=>by rw [←ds];exact centroid_heavy_self_positive _ (mA i))
    (fun i j ij=>by rw [←ds];exact px _ (am i) _ (am j) (fun e=>ij (ai i j e)) (a0 i)) dis⟩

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
