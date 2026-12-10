import AWGNActualAllSingularMixedFrame
import AWGNPhysicalInitialTwoPairSingletonFrameRoute
import AWGNPhysicalInitialDivergentRetune
import AWGNPhysicalTwoPairEnergyGlue

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm IndexedRank OriginData orthogBlocks countSites)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

theorem physical_mixed_frame_along {m n d : Nat}
    (Z : Nat→CentroidBlock m→Fin d→R) (W : Nat→Fin n→Fin d→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop) (s : Nat→R) (K H Q S G : R)
    (h : PhysicalMixedFrameTail Z W o good s K H Q S G) (τ : Nat→Nat) (ts : StrictSteps τ) :
    PhysicalMixedFrameTail (fun t=>Z (τ t)) (fun t=>W (τ t)) o good (fun t=>s (τ t)) K H Q S G := by
  obtain ⟨shr,s0,H0,Q0,S0,G0,og,hW,⟨W0,WL⟩,own,same,gc,xc,sm,gs,xs,cap⟩ := h
  have J (X : Nat→R) (x : R) (h : RealConverges X x) := limit_along_strict_steps X x h τ ts
  exact ⟨fun D gd=>J _ _ (shr D gd),fun t=>s0 (τ t),H0,Q0,S0,G0,og,fun t=>hW (τ t),
    ⟨W0,fun i j=>J _ _ (WL i j)⟩,fun t=>own (τ t),fun t=>same (τ t),fun t=>gc (τ t),
    fun t=>xc (τ t),fun t=>sm (τ t),fun t=>gs (τ t),fun t=>xs (τ t),fun t=>cap (τ t)⟩

set_option maxHeartbeats 6500000 in
theorem actual_two_pairs_singleton_lower {m n f : Nat}
    {V : Fin m→Fin (n+3)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin (n+3)→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (rank : countSites C.singularTails=n)
    (K : R) (hk : 0≤K) (ht : ∀ t,0<T t) (hT : DivergesPositively T)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (A B : Fin 2→CentroidBlock m) (S : CentroidBlock m) (F : Fin f→CentroidBlock m)
    (ag : ∀ i,A i∈centroidBlocks C) (bg : ∀ i,B i∈centroidBlocks C)
    (sg : S∈centroidBlocks C) (fg : ∀ i,F i∈centroidBlocks C)
    (ba : ∀ i j,B i≠A j) (sa : ∀ i,S≠A i) (sb : ∀ i,S≠B i)
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j) (fs : ∀ i,F i≠S)
    (fi : ∀ i j,F i=F j→i=j)
    (cover : ∀ D∈centroidBlocks C,(∀ j,D≠A j)→D≠S→(∀ j,D≠B j)→∃ j,D=F j)
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+3)→R)
    (w0 : ∀ t D,0≤w t D)
    (wl : ∀ D∈centroidBlocks C,RealConverges (fun t=>w t D) (ω D))
    (vl : ∀ D∈centroidBlocks C,∀ j,RealConverges (fun t=>w t D*centroidCodeScaled X T t D j) (v D j))
    (mass : ∀ D∈centroidBlocks C,ω D+coordSize (v D)=1)
    (az : ∀ i,ω (A i)=0) (bz : ∀ i,ω (B i)=0) (sz : ω S=0) (fp : ∀ i,0<ω (F i))
    (cA cB : R) (ca : 0<cA) (cb : 0<cB)
    (ra : ∀ j,v (A 1) j= -(cA*v (A 0) j)) (rb : ∀ j,v (B 1) j= -(cB*v (B 0) j))
    (ab : dot (v (A 0)) (v (B 0))=0) (ast : dot (v (A 0)) (v S)=0) (bst : dot (v (B 0)) (v S)=0)
    (q : Fin f→Fin (n+3)→R)
    (ql : ∀ i j,RealConverges (fun t=>centroidCodeScaled X T t (F i) j) (q i j))
    (φ : R→R) (φ0 : ∀ u,0≤φ u) (φ1 : ∀ u,1+u≤φ u) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*(((2+f:Nat):R)*((2+f:Nat):R)-((2+f:Nat):R))-ε≤
      orderedTangentEnergy φ (T t*T t) (X t) := by
  apply eventual_lower_via_subsequence
  intro δ ds
  have DL (Y : Nat→R) (x : R) (h : RealConverges Y x) := limit_along_strict_steps Y x h δ ds
  obtain ⟨J,W,W0,o,H,Q,P,G,WL,frame⟩ := actual_all_singular_mixed_frame C full reg ho (fun t=>X (δ t))
    (fun i j=>DL _ _ (hX i j)) (fun t=>T (δ t)) rank K hk (fun t=>ht (δ t)) (divergence_along_strict_steps _ hT δ ds)
    (fun t=>cap (δ t))
  let ζ := fun t=>δ (t+J)
  let Z := fun t D=>centroidCodeScaled X T (ζ t) D
  let s := fun t=>(1:R)/T (ζ t)
  have init (E : Nat→R) (e : R) (h : RealConverges E e) :=
    convergence_after_common_tail _ _ (DL _ _ h) J
  have raw D (dg : D∈centroidBlocks C) :
      RealConverges (fun t=>rawCentroidInverse Z t D) (ω D) ∧
      ∀ j,RealConverges (fun t=>rawCentroidInverse Z t D*Z t D j) (v D j) :=
    inverse_profile_preserves_limits (fun t (_ : Fin 1)=>Z t D) (fun t=>w (ζ t) D) 0 (ω D) (v D)
      (fun t=>w0 (ζ t) D) (init _ _ (wl D dg)) (fun j=>init _ _ (vl D dg j)) (mass D dg)
  obtain ⟨τ,ts,a,b,route⟩ := physical_initial_two_pair_singleton_frame_route W W0 WL Z o (fun D=>D∈centroidBlocks C)
    s K H Q P G frame A B S ag bg ba sg sa sb F fg fa fb fs fi q (fun i j=>init _ _ (ql i j))
    ω v (fun D dg=>(raw D dg).1) (fun D dg=>(raw D dg).2) mass fp az bz sz cA cB ca cb ra rb ab ast bst
  have TL (Y : Nat→R) (y : R) (h : RealConverges Y y) := limit_along_strict_steps _ y (init _ _ h) τ ts
  have Fτ := physical_mixed_frame_along Z W o _ s K H Q P G frame τ ts
  have Cv i (na : ∀ j,o i≠A j) (nt : o i≠S) (nb : ∀ j,o i≠B j) : ∃ j,o i=F j :=
    cover _ (frame.2.2.2.2.2.2.1 i) na nt nb
  rcases route with r|⟨q0,left|right⟩
  · refine ⟨fun t=>τ t+J,?_⟩
    exact two_pair_raw_mean_energy C full reg ho (fun t=>X (ζ (τ t))) (fun i j=>TL _ _ (hX i j))
      (fun t=>T (ζ (τ t))) A B F ag bg fg ba fa fb fi a.alpha b.alpha (fun t i=>le_of_lt (a.positive t i))
      (fun t i=>le_of_lt (b.positive t i)) a.mass b.mass φ φ0 φ1 r
  · obtain ⟨al,c,cl,cq,zero⟩ := left
    obtain ⟨I,θ,β,μ,μm,wb,bm,mq,mf,qf⟩ := physical_initial_divergent_retune
      (fun t=>W (τ t)) W0 (fun i j=>limit_along_strict_steps _ _ (WL i j) τ ts)
      (fun t=>Z (τ t)) o _ (fun t=>s (τ t)) K H Q P G Fτ (fun t=>inverse_positive_of_positive _ (ht _))
      A B S ag bg ba sg sa sb F fg fa fb fs q (fun i j=>TL _ _ (ql i j)) Cv
      ω v (fun D gd=>limit_along_strict_steps _ _ (raw D gd).1 τ ts)
      (fun D gd j=>limit_along_strict_steps _ _ ((raw D gd).2 j) τ ts) mass az bz sz cA cB ca cb ra rb
      ab ast bst a b al c cl cq zero
    have IL (Y : Nat→R) (y : R) (h : RealConverges Y y) := convergence_after_common_tail _ _ (TL _ _ h) I
    refine ⟨fun t=>τ (t+I)+J,?_⟩
    exact pair_singleton_retuned_energy C full reg ho (fun t=>X (ζ (τ (t+I)))) (fun i j=>IL _ _ (hX i j))
      (fun t=>T (ζ (τ (t+I)))) A B S F ag bg sg fg ba (fun i=>Ne.symm (sb i)) fa fb fs fi θ β μ
      (fun t i=>le_of_lt (wb t i).1) (fun t i=>le_of_lt (wb t i).2) (fun t=>le_of_lt (μm t).2)
      (fun t=>(μm t).1) bm φ φ0 φ1 mq mf qf
      (fun i j=>by
        change RealConverges (fun t=>centroidCodeScaled X T (ζ (τ (t+I))) (F i) j) 0
        rw [←congrFun (q0 i) j]
        exact IL _ _ (ql i j))
  · obtain ⟨bl,c,cl,cq,zero⟩ := right
    have ab' : dot (v (B 0)) (v (A 0))=0 := by rw [dot_comm];exact ab
    have ba' i j : A i≠B j := Ne.symm (ba j i)
    obtain ⟨I,θ,β,μ,μm,wb,bm,mq,mf,qf⟩ := physical_initial_divergent_retune
      (fun t=>W (τ t)) W0 (fun i j=>limit_along_strict_steps _ _ (WL i j) τ ts)
      (fun t=>Z (τ t)) o _ (fun t=>s (τ t)) K H Q P G Fτ (fun t=>inverse_positive_of_positive _ (ht _))
      B A S bg ag ba' sg sb sa F fg fb fa fs q (fun i j=>TL _ _ (ql i j)) (fun i b t a=>Cv i a t b)
      ω v (fun D gd=>limit_along_strict_steps _ _ (raw D gd).1 τ ts)
      (fun D gd j=>limit_along_strict_steps _ _ ((raw D gd).2 j) τ ts) mass bz az sz cB cA cb ca rb ra
      ab' bst ast b a bl c cl cq zero
    have IL (Y : Nat→R) (y : R) (h : RealConverges Y y) := convergence_after_common_tail _ _ (TL _ _ h) I
    refine ⟨fun t=>τ (t+I)+J,?_⟩
    exact pair_singleton_retuned_energy C full reg ho (fun t=>X (ζ (τ (t+I)))) (fun i j=>IL _ _ (hX i j))
      (fun t=>T (ζ (τ (t+I)))) B A S F bg ag sg fg ba' (fun i=>Ne.symm (sa i)) fb fa fs fi θ β μ
      (fun t i=>le_of_lt (wb t i).1) (fun t i=>le_of_lt (wb t i).2) (fun t=>le_of_lt (μm t).2)
      (fun t=>(μm t).1) bm φ φ0 φ1 mq mf qf
      (fun i j=>by
        change RealConverges (fun t=>centroidCodeScaled X T (ζ (τ (t+I))) (F i) j) 0
        rw [←congrFun (q0 i) j]
        exact IL _ _ (ql i j))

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
