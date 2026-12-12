import AWGNWeightedSpanningHeavyFamily
import AWGNEighthTwoPairsTwoRegularLabels
import AWGNEighthActualTwoPairsTwoRegularComplete

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum IndexedRank OriginData orthogBlocks countSites CoordinateIndependent VectorBlock)

set_option maxHeartbeats 2600000 in
theorem weighted_eighth_two_pairs_two_regular_lower {m n : Nat}
    {V : Fin m→Fin (n+4)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (hKept : countSites C.keptBlocks=n)
    (X : Nat→Fin m→Fin (n+4)→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (T : Nat→R) (hT : DivergesPositively T) (ht : ∀ t,0<T t)
    (K : R) (hk0 : 0≤K) (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+4)→R)
    (h0 : ∀ t B,0≤w t B)
    (hw : ∀ B∈centroidBlocks C,RealConverges (fun t=>w t B) (ω B))
    (hv : ∀ B∈centroidBlocks C,∀ j,RealConverges (fun t=>w t B*T t*B.center X t j) (v B j))
    (mass : ∀ B∈centroidBlocks C,ω B+coordSize (v B)=1)
    (finite : ∀ B∈centroidBlocks C,0<ω B→∀ j,RealConverges (fun t=>T t*B.center X t j) (v B j/ω B))
    (φ : R→R) (φ0 : ∀ u,0≤φ u) (φ1 : ∀ u,1+u≤φ u)
    (HH FF : List (CentroidBlock m)) (Hn : HH.Nodup) (Fn : FF.Nodup)
    (HS : HH⊆centroidBlocks C) (FS : FF⊆centroidBlocks C)
    (hz : ∀ i∈HH,ω i=0) (fp : ∀ i∈FF,0<ω i)
    (y : Fin HH.length→Fin 4→R) (u : Fin HH.length→R) (up : ∀ i,0<u i)
    (g : ∀ i j,dot (v (HH.get i)) (v (HH.get j))=dot (y i) (y j))
    (nonac : ∀ i j,i≠j→dot (fun l=>y i l/u i) (fun l=>y j l/u j)≤0)
    {L₀ : List (VectorBlock R 4)} {O₀ : OriginData (fun i j=>y i j/u i) L₀} (C₀ : IndexedRank (fun i j=>y i j/u i) O₀)
    (OC : O₀.flatten.Perm (List.finRange HH.length))
    (conn : ∀ D∈L₀,AwgnFieldProjection.ConnectedUnitBlock D) (OO : L₀.Pairwise orthogBlocks)
    (A0 B0 : VectorBlock R 4) (sg : C₀.singularBlocks=[A0,B0])
    (a2 : A0.count=2) (b2 : B0.count=2) (dr : countSites C₀.regularBlocks=2) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((((FF.length+2:Nat):R))*(((FF.length+2:Nat):R))-((FF.length+2:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  classical
  obtain ⟨A,D,am,dm,az,dz,AI,dis,DJ,da,orth,DE,DI,off,opp,⟨l,lp,lz⟩⟩ :=
    eighth_two_pairs_two_regular_labels (centroidBlocks C) HH Hn HS ω v hz mass y u up g nonac
      C₀ OC conn OO A0 B0 sg a2 b2 dr
  let f := FF.length
  let F := fun i : Fin f=>FF.get i
  let vf := fun i j=>v (F i) j/ω (F i)
  let cA := fun i=>Classical.choose (opp i).2
  have cAp i := (Classical.choose_spec (opp i).2).1
  have oppA i := (Classical.choose_spec (opp i).2).2
  have fm i : F i∈centroidBlocks C := FS (FF.get_mem _)
  have fpos i : 0<ω (F i) := fp _ (FF.get_mem _)
  have fd i j k : F i≠A j k := by
    intro E
    have p := fpos i
    rw [E,az] at p
    grind only
  have df i j : D i≠F j := by
    intro E
    have p := fpos j
    rw [←E,dz] at p
    grind only
  have fj : Function.Injective F := by
    intro a b E
    exact nodup_list_get_inj Fn _ _ E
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
  obtain ⟨τ,_,lower⟩ := eighth_actual_two_pairs_two_regular_complete_subsequence C full reg ho
    (fun t=>X (σ t)) (fun i j=>LL _ _ (hX i j)) (fun t=>T (σ t)) A D F dm da df AI DJ dis fd fj am fm rank K hk0
    (fun t=>ht _) hT' (fun t=>cap _) (fun t=>w (σ t)) ω v vf (fun t=>h0 _)
    (fun D dh=>LL _ _ (hw D dh)) (fun D dh j=>LL _ _ (lim D dh j)) mass az dz
    (fun i k=>DE i 0 k) DI off (fun i=>(opp i).1) cA cAp oppA l lp lz
    (fun i j ne=>orth i j ne 0 0) (fun i j=>LL _ _ (finite _ (fm i) (fpos i) j)) φ φ0 φ1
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
