import AWGNFourteenthFivePairSelectors
import AWGNFourteenthDoubleDisjointClosedSevenResidual
import AWGNDependentFamilyEnergyFive
import AWGNMixedDependentFamilyEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum IndexedRank OriginData orthogBlocks countSites)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 20000000 in
theorem fourteenth_actual_five_pairs_two_regular_energySevenResidual {m n f : Nat}
    {V : Fin m→Fin (n+7)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin (n+7)→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (rank : countSites C.singularTails=n)
    (K : R) (hk0 : 0≤K) (ht : ∀ t,0<T t) (hT : DivergesPositively T)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R) (val : CentroidBlock m→Fin (n+7)→R)
    (w0 : ∀ t D,0≤w t D)
    (wl : ∀ D∈centroidBlocks C,RealConverges (fun t=>w t D) (ω D))
    (vl : ∀ D∈centroidBlocks C,∀ j,RealConverges (fun t=>w t D*centroidCodeScaled X T t D j) (val D j))
    (mass : ∀ D∈centroidBlocks C,ω D+coordSize (val D)=1)
    (Lab : FivePairsTwoRegularLabelsSevenResidual (centroidBlocks C) ω val)
    (F : Fin f→CentroidBlock m) (fm : ∀ i,F i∈centroidBlocks C) (fi : Function.Injective F)
    (fd : ∀ i j a,F i≠Lab.A j a) (df : ∀ a i,Lab.D a≠F i) (y : Fin f→Fin (n+7)→R)
    (hvF : ∀ i j,RealConverges (fun t=>centroidCodeScaled X T t (F i) j) (y i j))
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    ∃ σ : Nat→Nat, StrictSteps σ ∧
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((((5+f:Nat):R))*(((5+f:Nat):R))-((5+f:Nat):R))-ε≤
        orderedTangentEnergy φ (T (σ t)*T (σ t)) (X (σ t)) := by
  classical
  obtain ⟨σ,ss,solved|packet⟩ := fourteenth_actual_five_pairs_two_regular_beginSevenResidual C hfull reg ho X hX T rank K hk0 ht hT cap
    w ω val w0 wl vl mass Lab F fm fi fd df y hvF φ φ0 φ1
  · exact ⟨σ,ss,solved⟩
  obtain ⟨P⟩ := packet
  let Z := fun t=>centroidCodeScaled X T (σ t)
  let s := fun t=>(1:R)/T (σ t)
  have sP t : 0<s t := inverse_positive_of_positive _ (ht _)
  have sL : RealConverges s 0 := limit_along_strict_steps _ _ (inverse_diverging_scale_vanishes T ht hT) σ ss
  have key : (4+f)+1=5+f := by omega
  have one_group (r : Fin 5) (A : Fin 4→CentroidBlock m)
      (ag : ∀ i,A i∈centroidBlocks C) (aB : ∀ i j k,A i≠Lab.A (spare_four_of_fiveSevenResidual r j) k)
      (aF : ∀ i j,A i≠F j)
      (τ : Nat→Nat) (ts : StrictSteps τ) (γ : Nat→Fin 4→R)
      (γp : ∀ t i,0≤γ t i) (γm : ∀ t,finSum (γ t)=1)
      (ed : HasTargetDotEdges ((4+f)+1) (fun t=>Fin.cases (coordinates (fun i=>Z (τ t) (A i)) (γ t))
        (Fin.addCases (fun i=>coordinates (fun j=>Z (τ t) (Lab.A (spare_four_of_fiveSevenResidual r i) j))
          ((P.pk (spare_four_of_fiveSevenResidual r i)).α (τ t))) (fun i=>Z (τ t) (F i))))) :
      ∃ χ : Nat→Nat,StrictSteps χ ∧
        ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((((5+f:Nat):R))*(((5+f:Nat):R))-((5+f:Nat):R))-ε≤
          orderedTangentEnergy φ (T (χ t)*T (χ t)) (X (χ t)) := by
    let χ := fun t=>σ (τ t)
    have hs := strict_steps_compose_sequences σ τ ss ts
    refine ⟨χ,hs,?_⟩
    rw [←key]
    exact mixed_first_dependent_simplex_family_energy (fun _ : Fin 4=>1) C hfull reg ho (fun t=>X (χ t))
      (fun i j=>limit_along_strict_steps _ _ (hX i j) χ hs) (fun t=>T (χ t)) A
      (fun i=>Lab.A (spare_four_of_fiveSevenResidual r i)) F ag (fun i=>Lab.am (spare_four_of_fiveSevenResidual r i)) fm
      aB aF (fun i j k=>Ne.symm (fd k (spare_four_of_fiveSevenResidual r i) j))
      (fun i j ne=>Lab.aa _ _ (fun e=>ne (spare_four_of_five_injectiveSevenResidual r _ _ e))) fi γ
      (fun t i=>(P.pk (spare_four_of_fiveSevenResidual r i)).α (τ t)) γp γm
      (fun t i j=>le_of_lt ((P.pk (spare_four_of_fiveSevenResidual r i)).ap (τ t) j))
      (fun t i=>(P.pk (spare_four_of_fiveSevenResidual r i)).am (τ t)) φ φ0 φ1 ed
  rcases P.selected_branches with ⟨r,wz,pos,anti,perp,perpF,active⟩|⟨r,r',rr,wz,wz',cross,others,fy,a,p,q,hp,hq,pv,qv⟩
  · let mk₁ (a : Fin 2) := appendReservedOwner (appendReservedOwner (Lab.A r) (Lab.D a)) (Lab.D (other_polar_label a))
    let mk₂ := pairRegularSites (Lab.A r) Lab.D
    have dis1 (a : Fin 2) (Q : CentroidBlock m) (qa : ∀ i,Q≠Lab.A r i) (qd : ∀ i,Q≠Lab.D i) j :
        Q≠mk₁ a j := by
      refine Fin.addCases (m:=3) (n:=1) (motive:=fun j=>Q≠mk₁ a j) ?_ ?_ j
      · intro j
        simp only [mk₁,append_reserved_owner_left]
        exact Fin.addCases (m:=2) (n:=1) (motive:=fun j=>Q≠appendReservedOwner (Lab.A r) (Lab.D a) j)
          (fun i=>by simpa only [append_reserved_owner_left] using qa i)
          (fun i=>by simpa only [append_reserved_owner_right] using qd a) j
      · intro i;simpa only [mk₁,append_reserved_owner_right] using qd (other_polar_label a)
    have mem1 (a : Fin 2) j : mk₁ a j∈centroidBlocks C := by
      refine Fin.addCases (m:=3) (n:=1) (motive:=fun j=>mk₁ a j∈centroidBlocks C) ?_ ?_ j
      · intro j
        simp only [mk₁,append_reserved_owner_left]
        exact Fin.addCases (m:=2) (n:=1) (motive:=fun j=>appendReservedOwner (Lab.A r) (Lab.D a) j∈centroidBlocks C)
          (fun i=>by simpa only [append_reserved_owner_left] using Lab.am r i)
          (fun i=>by simpa only [append_reserved_owner_right] using Lab.dm a) j
      · intro i;simpa only [mk₁,append_reserved_owner_right] using Lab.dm (other_polar_label a)
    have mem2 j : mk₂ j∈centroidBlocks C := Fin.addCases (m:=2) (n:=2) (motive:=fun j=>mk₂ j∈centroidBlocks C)
      (fun j=>by simpa only [mk₂,pairRegularSites,Fin.addCases_left] using Lab.am r j)
      (fun j=>by simpa only [mk₂,pairRegularSites,Fin.addCases_right] using Lab.dm j) j
    have dis2 Q (qa : ∀ j,Q≠Lab.A r j) (qd : ∀ i,Q≠Lab.D i) j : Q≠mk₂ j :=
      Fin.addCases (m:=2) (n:=2) (motive:=fun j=>Q≠mk₂ j)
        (fun j=>by simpa only [mk₂,pairRegularSites,Fin.addCases_left] using qa j)
        (fun j=>by simpa only [mk₂,pairRegularSites,Fin.addCases_right] using qd j) j
    have BtoA j a : ∀ i,Lab.A (spare_four_of_fiveSevenResidual r j) a≠Lab.A r i :=
      Lab.aa _ _ (spare_four_of_five_avoidsSevenResidual r j) a
    have BtoD j a : ∀ i,Lab.A (spare_four_of_fiveSevenResidual r j) a≠Lab.D i := fun i=>Ne.symm (Lab.ad i _ a)
    rcases active with both|⟨a,ap,az⟩
    · obtain ⟨τ,ts,θ,θp,θm,ed⟩ := P.full_support_closed hk0 sP sL mass fm fd df r wz pos both (fun i h a=>perp i h a (both a)) (fun i a=>perpF i a (both a))
      exact one_group r mk₂ mem2
        (fun i j k=>Ne.symm (dis2 _ (BtoA j k) (BtoD j k) i))
        (fun i j=>Ne.symm (dis2 _ (fd j r) (fun k=>Ne.symm (df k j)) i)) τ ts θ θp θm ed
    · obtain ⟨τ,ts,θ,θp,θm,ed⟩ := P.single_support_closed hk0 sP mass fm fi fd df r a wz pos ap az (fun i h=>perp i h a ap) (fun i=>perpF i a ap)
      exact one_group r (mk₁ a) (mem1 a)
        (fun i j k=>Ne.symm (dis1 a _ (BtoA j k) (BtoD j k) i))
        (fun i j=>Ne.symm (dis1 a _ (fd j r) (fun k=>Ne.symm (df k j)) i)) τ ts θ θp θm ed
  · let ix := spare_three_of_fiveSevenResidual r r'
    have kr i : ix i≠r := (spare_three_of_five_validSevenResidual r r' i rr).1
    have kr' i : ix i≠r' := (spare_three_of_five_validSevenResidual r r' i rr).2
    have ixI : Function.Injective ix := fun i j h=>spare_three_of_five_injectiveSevenResidual r r' i j rr h
    obtain ⟨τ,ts,α,β,αp,αm,βp,βm,ed⟩ := P.double_disjoint_closed hk0 sP mass fm fd df r r' rr
      a p q hp hq wz wz' pv qv cross (fun _ kr kr'=>(others _ kr kr').1)
      (fun _ kr kr'=>(others _ kr kr').2) fy
    let d := other_polar_label a
    let A0 := appendReservedOwner (Lab.A r) (Lab.D a)
    let A1 := appendReservedOwner (Lab.A r') (Lab.D d)
    let A2 := fun j=>Lab.A (ix j)
    let A := five_double_regular_groups A0 A1 A2
    let W := fun t=>five_double_regular_weights (α t) (β t) (fun j=>(P.pk (ix j)).α (τ t))
    have d01 : Lab.D a≠Lab.D d := fun h=>other_polar_label_ne a (Lab.di h).symm
    have pm j : A0 j∈centroidBlocks C := Fin.addCases (m:=2) (n:=1) (motive:=fun j=>A0 j∈centroidBlocks C)
      (fun j=>by simpa only [A0,append_reserved_owner_left] using Lab.am r j)
      (fun _=>by simpa only [A0,append_reserved_owner_right] using Lab.dm a) j
    have qm j : A1 j∈centroidBlocks C := Fin.addCases (m:=2) (n:=1) (motive:=fun j=>A1 j∈centroidBlocks C)
      (fun j=>by simpa only [A1,append_reserved_owner_left] using Lab.am r' j)
      (fun _=>by simpa only [A1,append_reserved_owner_right] using Lab.dm d) j
    have bm i : ∀ j,A i j∈centroidBlocks C :=
      Fin.cases (motive:=fun i=>∀ j,A i j∈centroidBlocks C) pm
        (fun i=>Fin.cases (motive:=fun i=>∀ j,A i.succ j∈centroidBlocks C) qm (fun i=>Lab.am (ix i)) i) i
    have dis0 Q (p : ∀ j,Q≠Lab.A r j) (q : Q≠Lab.D a) i : Q≠A0 i :=
      Fin.addCases (m:=2) (n:=1) (motive:=fun i=>Q≠A0 i)
        (fun i=>by simpa only [A0,append_reserved_owner_left] using p i)
        (fun i=>by simpa only [A0,append_reserved_owner_right] using q) i
    have dis1 Q (p : ∀ j,Q≠Lab.A r' j) (q : Q≠Lab.D d) i : Q≠A1 i :=
      Fin.addCases (m:=2) (n:=1) (motive:=fun i=>Q≠A1 i)
        (fun i=>by simpa only [A1,append_reserved_owner_left] using p i)
        (fun i=>by simpa only [A1,append_reserved_owner_right] using q) i
    have YX i j : A1 i≠A0 j := Fin.addCases (m:=2) (n:=1) (motive:=fun i=>A1 i≠A0 j)
      (fun i=>by simpa only [A1,append_reserved_owner_left] using dis0 _ (Lab.aa _ _ (Ne.symm rr) i) (Ne.symm (Lab.ad a r' i)) j)
      (fun i=>by simpa only [A1,append_reserved_owner_right] using dis0 _ (Lab.ad d r) (Ne.symm d01) j) i
    have CX h i j : A2 h i≠A0 j := dis0 _ (Lab.aa _ _ (kr h) i) (Ne.symm (Lab.ad a (ix h) i)) j
    have CY h i j : A2 h i≠A1 j := dis1 _ (Lab.aa _ _ (kr' h) i) (Ne.symm (Lab.ad d (ix h) i)) j
    have fdis k' h : ∀ j,F k'≠A h j :=
      Fin.cases (motive:=fun h=>∀ j,F k'≠A h j) (dis0 _ (fd k' r) (Ne.symm (df a k')))
        (fun h=>Fin.cases (motive:=fun h=>∀ j,F k'≠A h.succ j)
          (dis1 _ (fd k' r') (Ne.symm (df d k'))) (fun j=>fd k' (ix j)) h) h
    have distinct : ∀ i j,i≠j→∀ a b,A i a≠A j b := by
      intro i j
      refine Fin.cases (motive:=fun i=>i≠j→∀ a b,A i a≠A j b) ?_ ?_ i
      · refine Fin.cases (motive:=fun j=>0≠j→∀ a b,A 0 a≠A j b) (fun e=>False.elim (e rfl)) ?_ j
        intro j
        refine Fin.cases (motive:=fun j=>0≠j.succ→∀ a b,A 0 a≠A j.succ b)
          (fun _ a b=>Ne.symm (YX b a)) (fun j _ a b=>Ne.symm (CX j b a)) j
      · intro i
        refine Fin.cases (motive:=fun j=>i.succ≠j→∀ a b,A i.succ a≠A j b) ?_ ?_ j
        · exact Fin.cases (motive:=fun i=>i.succ≠0→∀ a b,A i.succ a≠A 0 b)
            (fun _ a b=>YX a b) (fun i _ a b=>CX i a b) i
        · intro j
          refine Fin.cases (motive:=fun i=>i.succ≠j.succ→∀ a b,A i.succ a≠A j.succ b) ?_ ?_ i
          · refine Fin.cases (motive:=fun j=>(0:Fin 4).succ≠j.succ→∀ a b,A (0:Fin 4).succ a≠A j.succ b)
              (fun e=>False.elim (e rfl)) (fun j _ a b=>Ne.symm (CY j b a)) j
          · intro i
            refine Fin.cases (motive:=fun j=>i.succ.succ≠j.succ→∀ a b,A i.succ.succ a≠A j.succ b)
              (fun _ a b=>CY i a b) ?_ j
            intro j h a b
            exact Lab.aa _ _ (fun e=>h (congrArg (fun u : Fin 3=>u.succ.succ) (ixI e))) a b
    have W0 t i : ∀ j,0≤W t i j :=
      Fin.cases (motive:=fun i=>∀ j,0≤W t i j) (fun j=>le_of_lt (αp t j))
        (fun i=>Fin.cases (motive:=fun i=>∀ j,0≤W t i.succ j) (fun j=>le_of_lt (βp t j))
          (fun i j=>le_of_lt ((P.pk (ix i)).ap (τ t) j)) i) i
    have W1 t i : finSum (W t i)=1 :=
      Fin.cases (motive:=fun i=>finSum (W t i)=1) (αm t)
        (fun i=>Fin.cases (motive:=fun i=>finSum (W t i.succ)=1) (βm t) (fun i=>(P.pk (ix i)).am (τ t)) i) i
    let χ := fun t=>σ (τ t)
    have cs := strict_steps_compose_sequences σ τ ss ts
    refine ⟨χ,cs,?_⟩
    exact dependent_family_target_dot_edges_energy five_double_regular_group_pred (by omega) C hfull reg ho
      (fun t=>X (χ t)) (fun i j=>limit_along_strict_steps _ _ (hX i j) χ cs) (fun t=>T (χ t))
      A F bm fm (fun i j l=>Ne.symm (fdis l i j)) distinct fi W W0 W1 φ φ0 φ1 ed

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
