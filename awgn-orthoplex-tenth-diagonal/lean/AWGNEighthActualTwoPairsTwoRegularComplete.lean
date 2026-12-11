import AWGNEighthActualTwoPairsTwoRegularProperRemaining
import AWGNPairSingletonOrthogonalTerminalClosure

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent finSum IndexedRank OriginData orthogBlocks countSites)
open AwgnFieldToolkit (le_of_lt mul_nonneg)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 6000000 in
theorem eighth_actual_two_pairs_two_regular_complete_subsequence {m n f : Nat}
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
      (∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((((f+2:Nat):R))*(((f+2:Nat):R))-((f+2:Nat):R))-ε≤
        orderedTangentEnergy φ (T (σ t)*T (σ t)) (X (σ t))) := by
  classical
  obtain ⟨σ,ss,out⟩ := eighth_actual_two_pairs_two_regular_only_proper_single_divergent C hfull reg ho X hX T
    A D F dm da df AI DJ dis fd fi am fm rank K hk0 ht hT cap w ω val y w0 wl vl mass az dz DE DI off opp cA cAp oppA l lp lz orth hvF φ φ0 φ1
  rcases out with done|⟨W,W0,o,H,Q,S,G,fr,pk,Qp,WL,omL,vL,fL,i,iz,ip,a,b,ab,ort,Aform,Bform,Fform⟩
  · exact ⟨σ,ss,done⟩
  obtain ⟨r,rp,rel⟩ := Aform
  obtain ⟨vr,vr0,vrE⟩ := Bform
  let fc := fun j=>Classical.choose (Fform j)
  have f0 j : 0≤fc j := (Classical.choose_spec (Fform j)).1
  have fE j := (Classical.choose_spec (Fform j)).2
  let Z := fun t=>centroidCodeScaled X T (σ t)
  let s := fun t=>(1:R)/T (σ t)
  have ni : i≠i.rev := by
    intro H
    have r : i.rev.val=1-i.val := by simp [Fin.rev]
    have c := congrArg (fun x : Fin 2=>x.val) H
    omega
  have AP k : 0<dot (val (A k 0)) (val (A k 0)) := by
    apply centroid_heavy_self_positive
    have H := mass _ (am k 0)
    rwa [az,AwgnFieldToolkit.zero_add] at H
  have DP k : 0<dot (val (D k)) (val (D k)) := by
    apply centroid_heavy_self_positive
    have H := mass _ (dm k)
    rwa [dz,AwgnFieldToolkit.zero_add] at H
  let pc := simplex_covering_from_opposite_pair (pk i.rev) (cA i.rev) (oppA i.rev)
  have BV : pc.val=(fun k=>(-vr)*val (D b) k) := by
    change (pk i.rev).val=_
    rw [vrE];funext k;grind only
  have FL j k : RealConverges (fun t=>Z t (F j) k) ((-fc j)*val (D b) k) := by
    have E := congrFun (fE j) k
    have Eq : y j k=(-fc j)*val (D b) k := by grind only
    simpa only [←Eq] using fL j k

  have sL : RealConverges s 0 := limit_along_strict_steps _ _ (inverse_diverging_scale_vanishes T ht hT) σ ss
  obtain ⟨τ,ts,out⟩ := fixed_pair_singleton_orthogonal_terminal_closure W W0 WL Z o
    (fun D=>D∈centroidBlocks C) s K H Q S G hk0 (fun t=>inverse_positive_of_positive _ (ht _)) sL fr
    (A i) (A i.rev) (D a) (D b) (am i) (am i.rev) (dm a) (dm b) (AI i) (da a i)
    (dis _ _ (Ne.symm ni)) (fun j=>Ne.symm (da a i.rev j)) (da b i) (fun h=>ab (DJ h).symm)
    val ω (az i.rev) (dz a) (dz b) (pk i) pc (cA i) (cAp i) (oppA i) (l i.rev) (lp i.rev) (lz i.rev)
    iz ip r rp (-vr) (by grind only) BV rel (AP i) (DP a) (DE i a) (AP i.rev) (orth _ _ ni) (DE i.rev a)
    (DE i b) (DE i.rev b) ort F fm (fun j=>fd j i) (fun j=>fd j i.rev) fi (fun j=>Ne.symm (df a j))
    (fun j=>Ne.symm (df b j)) (fun j=>Ne.symm (da b i.rev j))
    (fun j=> -fc j) (fun j=>by have H:=f0 j;grind only) FL (DP b) omL vL
  let ψ := fun t=>σ (τ t)
  have ps := strict_steps_compose_sequences σ τ ss ts
  refine ⟨ψ,ps,?_⟩
  have go {a' : Nat} (P : Fin (a'+1)→CentroidBlock m) (pm : ∀ j,P j∈centroidBlocks C)
      (dB : ∀ j k,P j≠A i.rev k) (dF : ∀ k j,F k≠P j) (γ : Nat→Fin (a'+1)→R)
      (γp : ∀ t j,0<γ t j) (γm : ∀ t,finSum (γ t)=1)
      (edges : HasTargetDotEdges (f+2) (fun t=>Fin.cases
        (coordinates (fun j=>Z (τ t) (P j)) (γ t))
        (Fin.cases (coordinates (fun j=>Z (τ t) (A i.rev j)) ((pk i.rev).α (τ t))) (fun j=>Z (τ t) (F j))))) :
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((((f+2:Nat):R))*(((f+2:Nat):R))-((f+2:Nat):R))-ε≤
        orderedTangentEnergy φ (T (ψ t)*T (ψ t)) (X (ψ t)) :=
    two_variable_macros_target_edges_energy C hfull reg ho (fun t=>X (ψ t))
      (fun i j=>limit_along_strict_steps _ _ (hX i j) ψ ps) (fun t=>T (ψ t)) P (A i.rev) F pm (am i.rev) fm
      dB dF (fun k=>fd k i.rev) fi γ (fun t=>(pk i.rev).α (τ t)) (fun t j=>le_of_lt (γp t j)) γm
      (fun t j=>le_of_lt ((pk i.rev).ap (τ t) j)) (fun t=>(pk i.rev).am (τ t)) φ φ0 φ1 edges
  let P := appendReservedOwner (A i) (D a)
  let Rr := appendReservedOwner P (D b)
  have pm j : P j∈centroidBlocks C := Fin.addCases (m:=2) (n:=1) (motive:=fun j=>P j∈centroidBlocks C)
    (fun j=>by simpa only [P,append_reserved_owner_left] using am i j)
    (fun j=>by simpa only [P,append_reserved_owner_right] using dm a) j
  have disP U (ua : ∀ j,U≠A i j) (ud : U≠D a) k : U≠P k :=
    Fin.addCases (m:=2) (n:=1) (motive:=fun k=>U≠P k)
      (fun j=>by simpa only [P,append_reserved_owner_left] using ua j)
      (fun j=>by simpa only [P,append_reserved_owner_right] using ud) k
  have rm k : Rr k∈centroidBlocks C := Fin.addCases (m:=3) (n:=1) (motive:=fun k=>Rr k∈centroidBlocks C)
    (fun j=>by simpa only [Rr,append_reserved_owner_left] using pm j)
    (fun _=>by simpa only [Rr,append_reserved_owner_right] using dm b) k
  have disR U (up : ∀ j,U≠P j) (ud : U≠D b) k : U≠Rr k :=
    Fin.addCases (m:=3) (n:=1) (motive:=fun k=>U≠Rr k)
      (fun j=>by simpa only [Rr,append_reserved_owner_left] using up j)
      (fun j=>by simpa only [Rr,append_reserved_owner_right] using ud) k
  have Pn j k : A i.rev k≠P j := disP _ (dis _ _ (Ne.symm ni) k) (Ne.symm (da a i.rev k)) j
  have PF k j : F k≠P j := disP _ (fd k i) (Ne.symm (df a k)) j
  rcases out with ⟨γ,γp,γm,edges⟩|⟨γ,γp,γm,edges⟩
  · exact go P pm (fun j k=>Ne.symm (Pn j k)) PF γ γp γm edges
  · exact go Rr rm (fun j k=>Ne.symm (disR _ (fun j=>Pn j k) (Ne.symm (da b i.rev k)) j))
      (fun k=>disR _ (PF k) (Ne.symm (df b k))) γ γp γm edges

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
