import AWGNSixthOnlyTwoPairsSingleton
import AWGNActualFiveHeavyTwoPairsSingletonLabels
import AWGNActualTwoPairsSingletonLower

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot OriginData IndexedRank VectorBlock countSites ConnectedUnitBlock orthogBlocks)

set_option maxHeartbeats 4200000 in
theorem weighted_sixth_two_pairs_singleton_lower {m n k : Nat}
    {V : Fin m→Fin (n+3)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (hRank : C.singularCount=k+3)
    (rank : countSites C.singularTails=n)
    (X : Nat→Fin m→Fin (n+3)→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (T : Nat→R) (hT : DivergesPositively T) (ht : ∀ t,0<T t)
    (K : R) (hk : 0≤K) (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+3)→R)
    (w0 : ∀ t D,0≤w t D)
    (wl : ∀ D∈centroidBlocks C,RealConverges (fun t=>w t D) (ω D))
    (vl : ∀ D∈centroidBlocks C,∀ j,RealConverges (fun t=>w t D*T t*D.center X t j) (v D j))
    (mass : ∀ D∈centroidBlocks C,ω D+coordSize (v D)=1)
    (finite : ∀ D∈centroidBlocks C,0<ω D→∀ j,RealConverges (fun t=>T t*D.center X t j) (v D j/ω D))
    (res : WeightedSixthOnlyTwoPairsSingleton (centroidBlocks C) k ω v)
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((k:R)*(k:R)-(k:R))-ε≤
      orderedTangentEnergy φ (T t*T t) (X t) := by
  obtain ⟨H,F,Hn,Fn,HS,FS,Hz,Fp,llen,y,gram,u,up,unit,nonac,L₀,O₀,C₀,ff,_,ort,shape⟩ := res
  obtain ⟨A,B,S,ah,bh,sh,ba,sa,sb,coverH,ab,ast,bst,cA,cB,ca,cb,ra,rb⟩ :=
    actual_five_heavy_two_pairs_singleton_labels H Hn v y u up gram unit nonac C₀ ff ort shape
  let Fs := fun i : Fin F.length=>F.get i
  have fang i : 0<ω (Fs i) := Fp _ (F.get_mem _)
  have ag i := HS (ah i)
  have bg i := HS (bh i)
  have sg := HS sh
  have fg i := FS (F.get_mem i)
  have az i := Hz _ (ah i)
  have bz i := Hz _ (bh i)
  have sz := Hz _ sh
  have fa i j : Fs i≠A j := by
    intro h
    have P:=fang i
    rw [h,az] at P
    grind only
  have fb i j : Fs i≠B j := by
    intro h
    have P:=fang i
    rw [h,bz] at P
    grind only
  have fs i : Fs i≠S := by
    intro h
    have P:=fang i
    rw [h,sz] at P
    grind only
  have HFn : (H++F).Nodup := by
    apply List.nodup_append.mpr
    exact ⟨Hn,Fn,fun a ha b hb e=>by have Q:=Hz _ ha;have P:=Fp _ hb;rw [e] at Q;grind only⟩
  have HFsub : H++F⊆centroidBlocks C := fun D h=>
    (List.mem_append.mp h).elim (fun h=>HS h) (fun h=>FS h)
  have HFlen : (H++F).length=(centroidBlocks C).length := by
    rw [List.length_append,centroid_blocks_count,hRank,llen]
  have cover D (dg : D∈centroidBlocks C) (ha : ∀ j,D≠A j) (hs : D≠S) (hb : ∀ j,D≠B j) :
      ∃ i,D=Fs i := by
    rcases List.mem_append.mp (equal_length_nodup_subset_cover _ _ HFn HFsub HFlen dg) with h|h
    · rcases coverH D h with h|⟨i,h⟩|⟨i,h⟩
      · exact False.elim (hs h)
      · exact False.elim (ha _ h)
      · exact False.elim (hb _ h)
    · obtain ⟨i,h⟩ := List.get_of_mem h
      exact ⟨i,h.symm⟩
  have ql (D : CentroidBlock m) (dm : D∈centroidBlocks C) j :
      RealConverges (fun t=>w t D*centroidCodeScaled X T t D j) (v D j) := by
    have E : (fun t=>w t D*centroidCodeScaled X T t D j)=(fun t=>w t D*T t*D.center X t j) := by
      funext t
      unfold centroidCodeScaled
      grind only
    rw [E]
    exact vl D dm j
  have count : 2+F.length=k := by have H:=shape.1;omega
  have h := actual_two_pairs_singleton_lower C full reg ho X hX T rank K hk ht hT cap
    A B S Fs ag bg sg fg ba sa sb fa fb fs (nodup_list_get_inj Fn) cover w ω v w0 wl ql mass
    az bz sz fang cA cB ca cb ra rb ab ast bst (fun i j=>v (Fs i) j/ω (Fs i)) (fun i=>finite _ (fg i) (fang i)) φ φ0 φ1
  simpa only [count] using h

set_option maxHeartbeats 3600000 in
theorem sixth_diagonal_square_lower {r : Nat} (hr : 5≤r)
    (X : Nat→Fin (((r+r)+1)+1)→Fin (((r+2)+1)+1)→R) (T : Nat→R) (K : R)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hu : ∀ t i,dot (X t i) (X t i)=1)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
        orderedTangentEnergy φ (T t*T t) (X t) := by
  apply sixth_diagonal_reduce_to_two_pairs_singleton hr X T K hT ht hk hu cap φ hφ0 hφ1
  intro V Y U hU Upos _ capU _ _ hY L O C full ho _ cn reg _ w ω v w0 _ wl vl mass finite res
  have sr : C.singularCount=(r-2)+3 := by omega
  have rr : countSites C.singularTails=r+1 := by
    have n := full.length_eq
    rw [AwgnFieldProjection.origin_flatten_length,List.length_finRange] at n
    have p := C.split_cardinalities.1
    have q := C.kept_summary.1
    have e : countSites C.regularBlocks=0 := by rw [reg];rfl
    omega
  exact weighted_sixth_two_pairs_singleton_lower C full reg ho sr rr Y hY U hU Upos K hk capU
    w ω v w0 wl vl mass finite res φ hφ0 hφ1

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
