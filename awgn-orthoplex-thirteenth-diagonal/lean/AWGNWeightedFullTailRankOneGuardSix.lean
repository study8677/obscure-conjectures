import AWGNActualFullTailRankOneGuardEnergySix
import AWGNActualSingularFamilyWithSingletonFiveSixResidual
import AWGNTenthWeightedTwoPairsTriangleSingleton

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum IndexedRank OriginData orthogBlocks countSites CoordinateIndependent VectorBlock)

set_option maxHeartbeats 10000000 in
theorem weighted_full_tail_rank_one_guard_six {m n h f q : Nat}
    {V : Fin m→Fin (n+6)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (hKept : countSites C.keptBlocks=n)
    (X : Nat→Fin m→Fin (n+6)→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (T : Nat→R) (hT : DivergesPositively T) (ht : ∀ t,0<T t)
    (K : R) (hk0 : 0≤K) (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+6)→R)
    (h0 : ∀ t B,0≤w t B)
    (hw : ∀ B∈centroidBlocks C,RealConverges (fun t=>w t B) (ω B))
    (hv : ∀ B∈centroidBlocks C,∀ j,RealConverges (fun t=>w t B*T t*B.center X t j) (v B j))
    (mass : ∀ B∈centroidBlocks C,ω B+coordSize (v B)=1)
    (finite : ∀ B∈centroidBlocks C,0<ω B→∀ j,RealConverges (fun t=>T t*B.center X t j) (v B j/ω B))
    (φ : R→R) (φ0 : ∀ u,0≤φ u) (φ1 : ∀ u,1+u≤φ u)
    (HH FF : List (CentroidBlock m)) (Hn : HH.Nodup) (Fn : FF.Nodup)
    (HS : HH⊆centroidBlocks C) (FS : FF⊆centroidBlocks C)
    (hz : ∀ i∈HH,ω i=0) (fp : ∀ i∈FF,0<ω i) (len : HH.length=h) (fl : FF.length=f)
    (y : Fin h→Fin 6→R) (u : Fin h→R) (up : ∀ i,0<u i)
    (g : ∀ i j,dot (v (HH.get (Fin.cast len.symm i))) (v (HH.get (Fin.cast len.symm j)))=dot (y i) (y j))
    (nonac : ∀ i j,i≠j→dot (fun l=>y i l/u i) (fun l=>y j l/u j)≤0)
    {L₀ : List (VectorBlock R 6)} {O₀ : OriginData (fun i j=>y i j/u i) L₀} (C₀ : IndexedRank (fun i j=>y i j/u i) O₀)
    (OC : O₀.flatten.Perm (List.finRange h))
    (conn : ∀ D∈L₀,AwgnFieldProjection.ConnectedUnitBlock D) (OO : L₀.Pairwise orthogBlocks)
    (D0 : VectorBlock R 6) (rg : C₀.regularBlocks=[D0]) (d1 : D0.count=1)
    (sq : C₀.singularCount=q+1) (rk : q+1+5+1=h) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((((q+1+f:Nat):R))*(((q+1+f:Nat):R))-((q+1+f:Nat):R))-ε≤
      orderedTangentEnergy φ (T t*T t) (X t) := by
  let S := C₀.singularBlocks
  have ls : S.length=q+1 := C₀.anchor_count.2.trans sq
  obtain ⟨D,dm,dz,A0,am0,az0,da0,ad0,aa0,ai0,ort0,l0,lp0,lm0,lz0,aff0,P,EI⟩ :=
    actual_singular_family_rank_labels_with_singleton_fiveSixResidual (r:=5) (centroidBlocks C) HH Hn HS len ω v hz mass y u up g nonac
      C₀ OC conn OO D0 rg d1 (by change S.length+5+1=h; rw [ls]; exact rk)
  let idx : Fin (q+1)→Fin S.length := Fin.cast ls.symm
  let a := fun i=>(S.get (idx i)).count-1
  let A := fun i j=>A0 (idx i) j
  let l := fun i j=>l0 (idx i) j
  have ii : Function.Injective idx := fun x y e=>Fin.ext (congrArg (fun j : Fin S.length=>j.val) e)
  let pick : Fin 5→Sigma (fun i : Fin (q+1)=>Fin (a i+1)) := fun i=>
    ⟨Fin.cast ls (P i).1,
      Fin.cast (congrArg (fun k : Fin S.length=>(S.get k).count-1+1)
        (show (P i).1=idx (Fin.cast ls (P i).1) by simp [idx])) (P i).2⟩
  have ep : (fun j=>v (A (pick j).1 (pick j).2))=(fun i=>v (A0 (P i).1 (P i).2)) := by
    funext j
    change v (A0 (idx (Fin.cast ls (P j).1)) _) = v (A0 (P j).1 (P j).2)
    have transport (k : Fin S.length) (e : (P j).1=k) :
        v (A0 k (Fin.cast (congrArg (fun x : Fin S.length=>(S.get x).count-1+1) e) (P j).2)) =
          v (A0 (P j).1 (P j).2) := by cases e; rfl
    exact transport _ (by simp [idx])
  have ti i : CoordinateIndependent (fun j : Fin (a i)=>v (A i j.succ)) :=
    positive_affine_dependency_tail_independent _ (l i) (lp0 _ 0) (lm0 _) (lz0 _) (aff0 _)
  let F := fun i : Fin f=>FF.get (Fin.cast fl.symm i)
  let yf := fun i j=>v (F i) j/ω (F i)
  have fm i : F i∈centroidBlocks C := FS (FF.get_mem _)
  have fpos i : 0<ω (F i) := fp _ (FF.get_mem _)
  have fd i j k : F i≠A j k := by
    intro E
    have H := az0 (idx j) k
    change ω (A j k)=0 at H
    have p := fpos i
    rw [E,H] at p
    grind only
  have df i : F i≠D := by
    intro e
    have H := fpos i
    rw [e,dz] at H
    grind only
  have fi : Function.Injective F := by
    intro a b E
    have hh := nodup_list_get_inj Fn _ _ E
    exact Fin.ext (congrArg (fun q : Fin FF.length=>q.val) hh)
  have rank : countSites C.singularTails=n := by
    have zz : countSites C.regularBlocks=0 := by simp [reg,countSites]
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
  let LL := fun (Y : Nat→R) (b : R) (hh : RealConverges Y b)=>limit_along_strict_steps Y b hh σ ss
  have hT' : DivergesPositively (fun t=>T (σ t)) := by
    intro b
    obtain ⟨N,H⟩ := hT b
    exact ⟨N,fun t ht=>H (σ t) (Nat.le_trans ht (AwgnBisection.strict_steps_ge_id σ ss t))⟩
  obtain ⟨τ,_,lower⟩ := actual_full_tail_rank_one_guard_energy_six C full reg ho
    (fun t=>X (σ t)) (fun i j=>LL _ _ (hX i j)) (fun t=>T (σ t))
    rank K hk0 (fun t=>ht _) hT' (fun t=>cap _)
    (fun t=>w (σ t)) ω v (fun t=>h0 _) (fun D dh=>LL _ _ (hw D dh)) (fun D dh j=>LL _ _ (lim D dh j))
    mass a A (fun i=>am0 (idx i)) (fun i=>ai0 (idx i)) (fun i j ne=>aa0 _ _ (fun e=>ne (ii e)))
    (fun i=>az0 (idx i)) D dm dz (fun i=>da0 (idx i)) (fun i=>ad0 (idx i))
    l (fun i=>lp0 (idx i)) (fun i=>lm0 (idx i)) (fun i=>lz0 (idx i)) (fun i=>aff0 (idx i))
    ti pick (by rw [ep];exact EI) F fm fi fd df yf (fun i j=>LL _ _ (finite _ (fm i) (fpos i) j)) φ φ0 φ1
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
