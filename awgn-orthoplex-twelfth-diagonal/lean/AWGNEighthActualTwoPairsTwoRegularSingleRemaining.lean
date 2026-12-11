import AWGNEighthActualTwoPairsTwoRegularBounded
import AWGNTwoPairsTwoRegularDoubleZero

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent finSum IndexedRank OriginData orthogBlocks countSites)
open AwgnFieldToolkit (le_of_lt mul_nonneg)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 28000000 in
theorem eighth_actual_two_pairs_two_regular_only_single_divergent {m n f : Nat}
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
          (∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j)) ∧ ∃ i,(pk i).weight=0 ∧ 0<(pk i.rev).weight) := by

  classical
  obtain ⟨σ,ss,out⟩ := eighth_actual_two_pairs_two_regular_bounded_subsequence C hfull reg ho X hX T
    A D F dm da df dis fd fi am fm rank K hk0 ht hT cap w ω val y w0 wl vl mass az dz DE DI off opp l lp lz orth hvF φ φ0 φ1
  rcases out with done|⟨W,W0,o,H,Q,S,G,fr,pk,Qp,WL,omL,vL,fL,z⟩
  · exact ⟨σ,ss,Or.inl done⟩
  by_cases both : ∀ i,(pk i).weight=0
  · let Z := fun t=>centroidCodeScaled X T (σ t)
    let s := fun t=>(1:R)/T (σ t)
    have AP i : 0<dot (val (A i 0)) (val (A i 0)) := by
      apply centroid_heavy_self_positive
      have H := mass _ (am i 0)
      rwa [az,AwgnFieldToolkit.zero_add] at H
    have DP i : 0<dot (val (D i)) (val (D i)) := by
      apply centroid_heavy_self_positive
      have H := mass _ (dm i)
      rwa [dz,AwgnFieldToolkit.zero_add] at H
    obtain ⟨i,j,ij,τ,ts,α,β,αp,αm,βp,βm,edges⟩ := two_pairs_two_regular_two_divergent_covering_edges W W0 WL Z o
      (fun D=>D∈centroidBlocks C) s K H Q S G hk0 (fun t=>inverse_positive_of_positive _ (ht _)) fr
      A D F am dm fm AI dis DJ da df fd fi val ω az dz pk cA cAp oppA l lp lz both AP DP orth DE DI off y fL omL vL
    let ψ := fun t=>σ (τ t)
    have ps := strict_steps_compose_sequences σ τ ss ts
    let A' := appendReservedOwner (A 0) (D i)
    let B' := appendReservedOwner (A 1) (D j)
    have gm (k : Fin 2) (r : Fin 2) (a : Fin 3) :
        appendReservedOwner (A k) (D r) a∈centroidBlocks C :=
      Fin.addCases (m:=2) (n:=1) (motive:=fun a=>appendReservedOwner (A k) (D r) a∈centroidBlocks C)
        (fun a=>by simpa only [append_reserved_owner_left] using am k a)
        (fun _=>by simpa only [append_reserved_owner_right] using dm r) a
    have disA U (ua : ∀ a,U≠A 0 a) (ud : U≠D i) a : U≠A' a :=
      Fin.addCases (m:=2) (n:=1) (motive:=fun a=>U≠A' a)
        (fun a=>by simpa only [A',append_reserved_owner_left] using ua a)
        (fun a=>by simpa only [A',append_reserved_owner_right] using ud) a
    have disB U (ub : ∀ a,U≠A 1 a) (ud : U≠D j) b : U≠B' b :=
      Fin.addCases (m:=2) (n:=1) (motive:=fun b=>U≠B' b)
        (fun b=>by simpa only [B',append_reserved_owner_left] using ub b)
        (fun b=>by simpa only [B',append_reserved_owner_right] using ud) b
    have dis' a b : A' a≠B' b := by
      apply Ne.symm
      refine Fin.addCases (m:=2) (n:=1) (motive:=fun b=>B' b≠A' a) ?_ ?_ b
      · intro q
        have e := disA (A 1 q) (dis 1 0 (by decide) q) (Ne.symm (da i 1 q)) a
        simpa only [B',append_reserved_owner_left] using e
      · intro q
        have e := disA (D j) (da j 0) (fun h=>ij (DJ h).symm) a
        simpa only [B',append_reserved_owner_right] using e
    exact ⟨ψ,ps,Or.inl (two_variable_macros_target_edges_energy C hfull reg ho (fun t=>X (ψ t))
      (fun i j=>limit_along_strict_steps _ _ (hX i j) ψ ps) (fun t=>T (ψ t)) A' B' F (gm 0 i) (gm 1 j) fm dis'
      (fun k=>disA (F k) (fd k 0) (Ne.symm (df i k))) (fun k=>disB (F k) (fd k 1) (Ne.symm (df j k))) fi
      α β (fun t a=>le_of_lt (αp t a)) αm (fun t a=>le_of_lt (βp t a)) βm φ φ0 φ1 edges)⟩
  · refine ⟨σ,ss,Or.inr ⟨W,W0,o,H,Q,S,G,fr,pk,Qp,WL,omL,vL,fL,?_⟩⟩
    obtain ⟨i,zi⟩ := z
    have hcase j : j=i ∨ j=i.rev := by
      have k : i.rev.val=1-i.val := by
        simp [Fin.rev]
      by_cases J : j.val=i.val
      · exact Or.inl (Fin.ext J)
      · exact Or.inr (Fin.ext (by omega))
    refine ⟨i,zi,?_⟩
    by_cases H : (pk i.rev).weight=0
    · exact False.elim (both (fun j=>by rcases hcase j with rfl|rfl;exact zi;exact H))
    · have X := (pk i.rev).weight0
      grind only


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
