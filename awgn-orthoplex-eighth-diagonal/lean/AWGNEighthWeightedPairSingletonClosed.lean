import AWGNEighthFivePairSingletonLabels
import AWGNEighthActualPairSingletonClosed
namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot OriginData IndexedRank VectorBlock countSites ConnectedUnitBlock orthogBlocks)

set_option maxHeartbeats 4200000 in
theorem weighted_eighth_two_pairs_singleton_lower {m n k : Nat}
    {V : Fin m→Fin (n+4)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (hRank : C.singularCount=k+4)
    (rank : countSites C.singularTails=n)
    (X : Nat→Fin m→Fin (n+4)→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (T : Nat→R) (hT : DivergesPositively T) (ht : ∀ t,0<T t)
    (K : R) (hk : 0≤K) (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+4)→R)
    (w0 : ∀ t D,0≤w t D)
    (wl : ∀ D∈centroidBlocks C,RealConverges (fun t=>w t D) (ω D))
    (vl : ∀ D∈centroidBlocks C,∀ j,RealConverges (fun t=>w t D*T t*D.center X t j) (v D j))
    (mass : ∀ D∈centroidBlocks C,ω D+coordSize (v D)=1)
    (finite : ∀ D∈centroidBlocks C,0<ω D→∀ j,RealConverges (fun t=>T t*D.center X t j) (v D j/ω D))
    (HH FF : List (CentroidBlock m)) (Hn : HH.Nodup) (Fn : FF.Nodup)
    (HS : HH⊆centroidBlocks C) (FS : FF⊆centroidBlocks C)
    (Hz : ∀ D∈HH,ω D=0) (Fp : ∀ D∈FF,0<ω D) (h5 : HH.length=5) (llen : HH.length+FF.length=k+4)
    (y : Fin HH.length→Fin 4→R) (u : Fin HH.length→R) (up : ∀ i,0<u i)
    (gram : ∀ i j,dot (v (HH.get i)) (v (HH.get j))=dot (y i) (y j))
    (unit : ∀ i,dot (fun j=>y i j/u i) (fun j=>y i j/u i)=1)
    (nonac : ∀ i j,i≠j→dot (fun l=>y i l/u i) (fun l=>y j l/u j)≤0)
    {L0 : List (VectorBlock R 4)} {O0 : OriginData (fun i j=>y i j/u i) L0}
    (C0 : IndexedRank (fun i j=>y i j/u i) O0)
    (ff : O0.flatten.Perm (List.finRange HH.length)) (ort : L0.Pairwise orthogBlocks)
    (A0 B0 D0 : VectorBlock R 4) (AB0 : C0.singularBlocks=[A0,B0])
    (a2 : A0.count=2) (b2 : B0.count=2) (DD0 : C0.regularBlocks=[D0]) (d1 : D0.count=1)
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((k:R)*(k:R)-(k:R))-ε≤
      orderedTangentEnergy φ (T t*T t) (X t) := by
  classical
  obtain ⟨A,B,S,ah,bh,sh,ai,bi,ba,sa,sb,coverH,ab,_,_,oppA,oppB,cA,cB,ca,cb,ra,rb⟩ :=
    eighth_five_heavy_two_pairs_singleton_labels HH Hn v y u up gram unit nonac C0 ff ort A0 B0 D0 AB0 a2 b2 DD0 d1
  let Fs := fun i : Fin FF.length=>FF.get i
  have fang i : 0<ω (Fs i) := Fp _ (FF.get_mem _)
  have ag i := HS (ah i)
  have bg i := HS (bh i)
  have sg := HS sh
  have fg i := FS (FF.get_mem i)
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
  have HFn : (HH++FF).Nodup := by
    apply List.nodup_append.mpr
    exact ⟨Hn,Fn,fun a ha b hb e=>by have Q:=Hz _ ha;have P:=Fp _ hb;rw [e] at Q;grind only⟩
  have HFsub : HH++FF⊆centroidBlocks C := fun D h=>
    (List.mem_append.mp h).elim (fun h=>HS h) (fun h=>FS h)
  have HFlen : (HH++FF).length=(centroidBlocks C).length := by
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
  have fi i j (e : Fs i=Fs j) : i=j := nodup_list_get_inj Fn i j e
  have inj := exterior_sites_distinct_injective A B S ai bi ba sa sb
  let rt : CentroidBlock m→Fin (FF.length+2) := fun E=>
    if h : ∃ i,Fs i=E then (Classical.choose h).succ.succ else
      if ∃ i,B i=E then (0:Fin (FF.length+1)).succ else 0
  have rA i : rt (A i)=0 := by
    have f : ¬∃ j,Fs j=A i := fun ⟨j,e⟩=>fa j i e
    have b : ¬∃ j,B j=A i := fun ⟨j,e⟩=>ba j i e
    simp only [rt,dite_eq_right f,ite_eq_right b]
  have rB i : rt (B i)=(0:Fin (FF.length+1)).succ := by
    have f : ¬∃ j,Fs j=B i := fun ⟨j,e⟩=>fb j i e
    have b : ∃ j,B j=B i := ⟨i,rfl⟩
    simp only [rt,dite_eq_right f,ite_eq_left b]
  have rS : rt S=0 := by
    have f : ¬∃ j,Fs j=S := fun ⟨j,e⟩=>fs j e
    have b : ¬∃ j,B j=S := fun ⟨j,e⟩=>sb j e.symm
    simp only [rt,dite_eq_right f,ite_eq_right b]
  have rF i : rt (Fs i)=i.succ.succ := by
    have f : ∃ j,Fs j=Fs i := ⟨i,rfl⟩
    simp only [rt,dite_eq_left f,Fin.succ_inj]
    exact fi _ _ (Classical.choose_spec f)
  have cov E (eg : E∈centroidBlocks C) (ne : ∀ j,E≠exteriorSites A B S j) : ∃ i,E=Fs i :=
    cover E eg (fun j=>by simpa only [exteriorSites_A] using ne (exteriorSiteA j))
      (by simpa only [exteriorSites_D] using ne exteriorSiteD)
      (fun j=>by simpa only [exteriorSites_B] using ne (exteriorSiteB j))
  have count : FF.length+1=k := by omega
  apply eventual_lower_via_subsequence (fun t=>orderedTangentEnergy φ (T t*T t) (X t))
  intro σ σs
  let Y := fun t=>X (σ t)
  let U := fun t=>T (σ t)
  have YL i j := limit_along_strict_steps _ _ (hX i j) σ σs
  have UL : DivergesPositively U := by
    have ge t : t≤σ t := by
      induction t with
      | zero => exact Nat.zero_le _
      | succ t ih => have P:=σs t;omega
    intro b
    obtain ⟨N,H⟩ := hT b
    exact ⟨N,fun t ht=>H (σ t) (Nat.le_trans ht (ge t))⟩
  have h := eighth_actual_two_pairs_exterior_lower_closed C full reg ho Y YL U A B S Fs ba fa fb sa sb fs fi
    ag bg fg sg inj rt rA rB rS rF rank K hk (fun t=>ht (σ t)) UL (fun t=>cap (σ t))
    (fun t=>w (σ t)) ω v (fun i j=>v (Fs i) j/ω (Fs i)) (fun t=>w0 (σ t))
    (fun E eg=>limit_along_strict_steps _ _ (wl E eg) σ σs)
    (fun E eg j=>limit_along_strict_steps _ _ (ql E eg j) σ σs) mass sz az bz fang
    oppA oppB cA cB ca cb ra rb ab cov
    (fun i j=>limit_along_strict_steps _ _ (finite _ (fg i) (fang i) j) σ σs) φ φ0 φ1
  obtain ⟨τ,_,lower⟩ := h
  exact ⟨τ,by simpa only [count,Y,U] using lower⟩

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
