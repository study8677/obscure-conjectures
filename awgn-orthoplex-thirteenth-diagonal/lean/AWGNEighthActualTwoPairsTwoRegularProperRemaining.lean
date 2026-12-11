import AWGNEighthActualTwoPairsTwoRegularSingleRemaining
import AWGNSingleDivergentFullOrProper

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent finSum IndexedRank OriginData orthogBlocks countSites)
open AwgnFieldToolkit (le_of_lt mul_nonneg)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 28000000 in
theorem eighth_actual_two_pairs_two_regular_only_proper_single_divergent {m n f : Nat}
    {V : Fin m→Fin (n+4)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin (n+4)→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (A : Fin 2→Fin 2→CentroidBlock m) (D : Fin 2→CentroidBlock m) (F : Fin f→CentroidBlock m)
    (dm : ∀ k,D k∈centroidBlocks C) (da : ∀ k i j,D k≠A i j) (df : ∀ k i,D k≠F i)
    (AI : ∀ i,Function.Injective (A i)) (DJ : Function.Injective D)
    (dis : ∀ i j,i≠j→∀ a b,A i a≠A j b) (fd : ∀ i j k,F i≠A j k) (fi : Function.Injective F)
    (am : ∀ i j,A i j∈centroidBlocks C) (fm : ∀ i,F i∈centroidBlocks C)
    (rank : countSites C.singularTails=n)
    (K : R) (hk0 : 0≤K) (ht : ∀ t,0<T t) (hT : DivergesPositively T)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R)
    (val : CentroidBlock m→Fin (n+4)→R) (y : Fin f→Fin (n+4)→R)
    (w0 : ∀ t D,0≤w t D)
    (wl : ∀ D∈centroidBlocks C,RealConverges (fun t=>w t D) (ω D))
    (vl : ∀ D∈centroidBlocks C,∀ j,RealConverges (fun t=>w t D*centroidCodeScaled X T t D j) (val D j))
    (mass : ∀ D∈centroidBlocks C,ω D+coordSize (val D)=1)
    (az : ∀ i j,ω (A i j)=0) (dz : ∀ k,ω (D k)=0)
    (DE : ∀ i k,dot (val (A i 0)) (val (D k))=0)
    (DI : CoordinateIndependent (fun k=>val (D k)))
    (off : ∀ i j,i≠j→dot (val (D i)) (val (D j))≤0)
    (opp : ∀ i,dot (val (A i 1)) (val (A i 0))<0)
    (cA : Fin 2→R) (cAp : ∀ i,0<cA i)
    (oppA : ∀ i j,val (A i 1) j= -(cA i*val (A i 0) j))
    (l : Fin 2→Fin 2→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>val (A i j)) (l i)=(fun _=>0))
    (orth : ∀ i j,i≠j→dot (val (A i 0)) (val (A j 0))=0)
    (hvF : ∀ i j,RealConverges (fun t=>centroidCodeScaled X T t (F i) j) (y i j))
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    ∃ σ : Nat→Nat, StrictSteps σ ∧
      ((∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((((f+2:Nat):R))*(((f+2:Nat):R))-((f+2:Nat):R))-ε≤
        orderedTangentEnergy φ (T (σ t)*T (σ t)) (X (σ t))) ∨
      ∃ (W : Nat→Fin n→Fin (n+4)→R) (W0 : Fin n→Fin (n+4)→R)
        (o : Fin n→CentroidBlock m) (H Q S G : R), 
        let Z := fun t=>centroidCodeScaled X T (σ t)
        let s := fun t=>(1:R)/T (σ t)
        let good := fun D=>D∈centroidBlocks C
        ∃ (_fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
          (pk : ∀ i,PairCoveringCompactOnFour W W0 Z o good (A i) s K S val id),
          0<Q ∧ (∀ i j,RealConverges (fun t=>W t i j) (W0 i j)) ∧
          (∀ D,good D→RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D)) ∧
          (∀ D,good D→∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (val D j)) ∧
          (∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j)) ∧ ∃ i,(pk i).weight=0 ∧ 0<(pk i.rev).weight ∧
          ∃ a b : Fin 2,a≠b ∧ dot (val (D a)) (val (D b))=0 ∧
            (∃ r:R,0<r ∧ ∀ k,(pk i).val k= -(r*val (D a) k)) ∧
            (∃ r:R,0≤r ∧ (pk i.rev).val=(fun k=> -(r*val (D b) k))) ∧
            (∀ u,∃ r:R,0≤r ∧ y u=(fun k=> -(r*val (D b) k)))) := by

  classical
  obtain ⟨σ,ss,out⟩ := eighth_actual_two_pairs_two_regular_only_single_divergent C hfull reg ho X hX T
    A D F dm da df AI DJ dis fd fi am fm rank K hk0 ht hT cap w ω val y w0 wl vl mass az dz DE DI off opp cA cAp oppA l lp lz orth hvF φ φ0 φ1
  rcases out with done|⟨W,W0,o,H,Q,S,G,fr,pk,Qp,WL,omL,vL,fL,i,iz,ip⟩
  · exact ⟨σ,ss,Or.inl done⟩
  let p : Fin 2→Fin 2 := Fin.cases i (fun _ : Fin 1=>i.rev)
  have ni : i≠i.rev := by
    intro H
    have r : i.rev.val=1-i.val := by simp [Fin.rev]
    have c := congrArg (fun x : Fin 2=>x.val) H
    omega
  have inj : Function.Injective p := by
    intro a b H
    have x : a=0 ∨ a=1 := by omega
    have y : b=0 ∨ b=1 := by omega
    rcases x with rfl|rfl <;> rcases y with rfl|rfl
    · rfl
    · exact False.elim (ni H)
    · exact False.elim (ni H.symm)
    · rfl
  let A0 := fun i=>A (p i)
  let pk0 := fun i=>pk (p i)
  let Z := fun t=>centroidCodeScaled X T (σ t)
  let s := fun t=>(1:R)/T (σ t)
  have sL : RealConverges s 0 := limit_along_strict_steps _ _ (inverse_diverging_scale_vanishes T ht hT) σ ss
  have AP k : 0<dot (val (A k 0)) (val (A k 0)) := by
    apply centroid_heavy_self_positive
    have H := mass _ (am k 0)
    rwa [az,AwgnFieldToolkit.zero_add] at H
  have DP k : 0<dot (val (D k)) (val (D k)) := by
    apply centroid_heavy_self_positive
    have H := mass _ (dm k)
    rwa [dz,AwgnFieldToolkit.zero_add] at H
  have res := two_pairs_two_regular_single_divergent_full_or_proper W W0 WL Z o (fun D=>D∈centroidBlocks C)
    s K H Q S G hk0 (fun t=>inverse_positive_of_positive _ (ht _)) sL fr A0 D F
    (fun a b=>am (p a) b) dm fm (AI i) (fun a b ne=>dis _ _ (fun h=>ne (inj h))) DJ
    (fun a b c=>da a (p b) c) df (fun a b c=>fd a (p b) c) fi val ω (fun a b=>az (p a) b) dz pk0
    (fun a=>cA (p a)) (fun a=>cAp (p a)) (fun a=>oppA (p a)) (fun a=>l (p a)) (fun a=>lp (p a)) (fun a=>lz (p a))
    iz ip (fun a=>AP (p a)) DP (fun a b ne=>orth _ _ (fun h=>ne (inj h))) (fun a=>DE (p a)) DI off y fL omL vL
  rcases res with ⟨τ,ts,α,αp,αm,edges⟩|proper
  · let ψ := fun t=>σ (τ t)
    have ps := strict_steps_compose_sequences σ τ ss ts
    let P := pairRegularSites (A i) D
    have pm j : P j∈centroidBlocks C := by
      refine Fin.addCases (m:=2) (n:=2) (motive:=fun j=>P j∈centroidBlocks C) ?_ ?_ j
      · intro j
        change pairRegularSites (A i) D (pairRegularA j)∈centroidBlocks C
        simpa only [pairRegular_A] using am i j
      · intro j
        change pairRegularSites (A i) D (pairRegularB j)∈centroidBlocks C
        simpa only [pairRegular_B] using dm j
    have disP U (ua : ∀ j,U≠A i j) (ud : ∀ j,U≠D j) k : U≠P k := by
      refine Fin.addCases (m:=2) (n:=2) (motive:=fun k=>U≠P k) ?_ ?_ k
      · intro j
        change U≠pairRegularSites (A i) D (pairRegularA j)
        simpa only [pairRegular_A] using ua j
      · intro j
        change U≠pairRegularSites (A i) D (pairRegularB j)
        simpa only [pairRegular_B] using ud j
    exact ⟨ψ,ps,Or.inl (two_variable_macros_target_edges_energy C hfull reg ho (fun t=>X (ψ t))
      (fun i j=>limit_along_strict_steps _ _ (hX i j) ψ ps) (fun t=>T (ψ t)) P (A i.rev) F pm (am i.rev) fm
      (fun a b=>Ne.symm (disP (A i.rev b) (dis _ _ (Ne.symm ni) b) (fun j=>Ne.symm (da j i.rev b)) a))
      (fun k=>disP (F k) (fd k i) (fun j=>Ne.symm (df j k))) (fun k=>fd k i.rev) fi
      α (fun t=>(pk i.rev).α (τ t)) (fun t a=>le_of_lt (αp t a)) αm
      (fun t a=>le_of_lt ((pk i.rev).ap (τ t) a)) (fun t=>(pk i.rev).am (τ t)) φ φ0 φ1 edges)⟩
  · exact ⟨σ,ss,Or.inr ⟨W,W0,o,H,Q,S,G,fr,pk,Qp,WL,omL,vL,fL,i,iz,ip,proper⟩⟩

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
