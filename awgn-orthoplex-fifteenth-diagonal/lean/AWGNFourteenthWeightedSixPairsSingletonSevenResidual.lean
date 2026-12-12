import AWGNWeightedSpanningHeavyFamily
import AWGNFourteenthActualSixPairsSingletonEnergySevenResidual
import AWGNActualSingularFamilyWithSingletonSixSevenResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum IndexedRank OriginData orthogBlocks countSites CoordinateIndependent VectorBlock)

set_option maxHeartbeats 2600000 in
theorem weighted_fourteenth_six_pairs_singleton_lowerSevenResidual {m n h f : Nat}
    {V : Fin m→Fin (n+7)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (hKept : countSites C.keptBlocks=n)
    (X : Nat→Fin m→Fin (n+7)→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (T : Nat→R) (hT : DivergesPositively T) (ht : ∀ t,0<T t)
    (K : R) (hk0 : 0≤K) (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+7)→R)
    (h0 : ∀ t B,0≤w t B)
    (hw : ∀ B∈centroidBlocks C,RealConverges (fun t=>w t B) (ω B))
    (hv : ∀ B∈centroidBlocks C,∀ j,RealConverges (fun t=>w t B*T t*B.center X t j) (v B j))
    (mass : ∀ B∈centroidBlocks C,ω B+coordSize (v B)=1)
    (finite : ∀ B∈centroidBlocks C,0<ω B→∀ j,RealConverges (fun t=>T t*B.center X t j) (v B j/ω B))
    (φ : R→R) (φ0 : ∀ u,0≤φ u) (φ1 : ∀ u,1+u≤φ u)
    (HH FF : List (CentroidBlock m)) (Hn : HH.Nodup) (Fn : FF.Nodup)
    (HS : HH⊆centroidBlocks C) (FS : FF⊆centroidBlocks C)
    (hz : ∀ i∈HH,ω i=0) (fp : ∀ i∈FF,0<ω i) (len : HH.length=h) (fl : FF.length=f)
    (y : Fin h→Fin 7→R) (u : Fin h→R) (up : ∀ i,0<u i)
    (g : ∀ i j,dot (v (HH.get (Fin.cast len.symm i))) (v (HH.get (Fin.cast len.symm j)))=dot (y i) (y j))
    (nonac : ∀ i j,i≠j→dot (fun l=>y i l/u i) (fun l=>y j l/u j)≤0)
    {L₀ : List (VectorBlock R 7)} {O₀ : OriginData (fun i j=>y i j/u i) L₀} (C₀ : IndexedRank (fun i j=>y i j/u i) O₀)
    (OC : O₀.flatten.Perm (List.finRange h))
    (conn : ∀ D∈L₀,AwgnFieldProjection.ConnectedUnitBlock D) (OO : L₀.Pairwise orthogBlocks)
    (D0 : VectorBlock R 7) (r0 : C₀.regularBlocks=[D0]) (d1 : D0.count=1) (nine : h=13) (three : C₀.singularCount=6)
    (pairs : ∀ B∈C₀.singularBlocks,B.count=2) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((((f+6:Nat):R))*(((f+6:Nat):R))-((f+6:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  let S := C₀.singularBlocks
  have lens : S.length=6 := C₀.anchor_count.2.trans three
  have rk : S.length+6+1=h := by omega
  obtain ⟨D,dm,dz,A0,am0,az0,da0,DE0,dis0,ai0,orth0,l0,lp0,lm0,lz0,aff0,pick,ei⟩ :=
    actual_singular_family_rank_labels_with_singleton_sixSevenResidual (r:=6) (centroidBlocks C) HH Hn HS len ω v hz mass y u up g nonac
      C₀ OC conn OO D0 r0 d1 rk
  let idx := fun i : Fin 6=>Fin.cast lens.symm i
  have eq i : (S.get (idx i)).count-1+1=2 := by rw [pairs _ (S.get_mem (idx i))]
  let I := fun i (j : Fin 2)=>Fin.cast (eq i).symm j
  let A := fun i j=>A0 (idx i) (I i j)
  let l := fun i j=>l0 (idx i) (I i j)
  have indi {i j : Fin 6} (h : idx i=idx j) : i=j := Fin.ext (congrArg (fun i : Fin S.length=>i.val) h)
  have Ai i : Function.Injective (A i) := fun a b h=>Fin.ext
    (congrArg (fun j : Fin ((S.get (idx i)).count-1+1)=>j.val) (ai0 (idx i) h))
  have dis i j (ne : i≠j) a b : A i a≠A j b := dis0 _ _ (fun h=>ne (indi h)) _ _
  have orth i j (ne : i≠j) : dot (v (A i 0)) (v (A j 0))=0 := orth0 _ _ (fun h=>ne (indi h)) _ _
  have lp i j : 0<l i j := lp0 _ _
  have lz i : coordinates (fun j=>v (A i j)) (l i)=(fun _=>0) := by
    funext j
    let s := fun q=>l0 (idx i) q*v (A0 (idx i) q) j
    change finSum (fun k : Fin 2=>s (Fin.cast (eq i).symm k))=0
    exact (cast_fin_sum (eq i).symm s).trans (congrFun (lz0 (idx i)) j)
  let F := fun i : Fin f=>FF.get (Fin.cast fl.symm i)
  let vf := fun i j=>v (F i) j/ω (F i)
  have fm i : F i∈centroidBlocks C := FS (FF.get_mem _)
  have fpos i : 0<ω (F i) := fp _ (FF.get_mem _)
  have fd i j k : F i≠A j k := by
    intro E
    have H := az0 (idx j) (I j k)
    change ω (A j k)=0 at H
    have p := fpos i
    rw [E,H] at p
    grind only
  have df i : D≠F i := by
    intro e
    have H := fpos i
    rw [←e,dz] at H
    grind only
  have fj : Function.Injective F := by
    intro a b E
    have h := nodup_list_get_inj Fn _ _ E
    exact Fin.ext (congrArg (fun q : Fin FF.length=>q.val) h)
  have rank : countSites C.singularTails=n := by
    have z : countSites C.regularBlocks=0 := by simp [reg,countSites]
    have p := C.split_cardinalities.1
    have q := C.kept_summary.1
    omega
  have lim (D : CentroidBlock m) (dm : D∈centroidBlocks C) t :
      RealConverges (fun s=>w s D*centroidCodeScaled X T s D t) (v D t) := by
    have H := hv D dm t
    unfold centroidCodeScaled
    have E : (fun s=>w s D*(T s*D.center X s t))=(fun s=>w s D*T s*D.center X s t) := by funext s;grind only
    rwa [E]
  apply eventual_lower_via_subsequence (fun t=>orderedTangentEnergy φ (T t*T t) (X t))
  intro σ ss
  let LL := fun (Y : Nat→R) (a : R) (h : RealConverges Y a)=>limit_along_strict_steps Y a h σ ss
  have hT' : DivergesPositively (fun t=>T (σ t)) := by
    intro a
    obtain ⟨N,H⟩ := hT a
    exact ⟨N,fun t ht=>H (σ t) (Nat.le_trans ht (AwgnBisection.strict_steps_ge_id σ ss t))⟩
  obtain ⟨τ,_,lower⟩ := fourteenth_actual_six_pairs_singleton_energy_subsequenceSevenResidual C full reg ho
    (fun t=>X (σ t)) (fun i j=>LL _ _ (hX i j)) (fun t=>T (σ t)) A D F dm (fun i j=>da0 (idx i) (I i j)) df Ai dis fd fj
    (fun i j=>am0 (idx i) (I i j)) fm rank K hk0 (fun t=>ht _) hT' (fun t=>cap _)
    (fun t=>w (σ t)) ω v vf (fun t=>h0 _) (fun D dh=>LL _ _ (hw D dh)) (fun D dh j=>LL _ _ (lim D dh j))
    mass (fun i j=>az0 (idx i) (I i j)) dz (fun i=>DE0 (idx i) (I i 0)) l lp lz orth (fun i j=>LL _ _ (finite _ (fm i) (fpos i) j)) φ φ0 φ1
  exact ⟨τ,lower⟩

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
