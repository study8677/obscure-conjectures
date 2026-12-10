import AWGNEighthExteriorVirtualFiniteReceiver
import AWGNVirtualOwnerUnitThreshold
import AWGNPhysicalFourInteriorResult
import AWGNRelativeScoreFinitePrefix
import AWGNResidualReceiverProjectionIrrelevant

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_le_mul_of_nonneg_left le_trans)

set_option maxHeartbeats 2900000 in
theorem eighth_exterior_dual_finite_raw_relative {m n d k : Nat}
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin d→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A B : Fin 2→CentroidBlock m) (E : CentroidBlock m)
    (F : Fin k→CentroidBlock m) (f : Fin k→Fin d→R)
    (fg : ∀ i,good (F i)) (fd : ∀ i j,F i≠exteriorSites A B E j)
    (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i)) (eg : good E)
    (ab : ∀ i j,A i≠B j) (ae : ∀ i,A i≠E) (be : ∀ i,B i≠E)
    (coverage : ∀ i,(∀ j,o i≠A j)→(∀ j,o i≠B j)→o i≠E→∃ j,o i=F j)
    (fl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (f i j))
    (s w u : Nat→R) (K H Q C G : R) (K0 : 0≤K)
    (frame : PhysicalMixedFrameTail Z W o good s K H Q C G)
    (α β Θ Γ : Nat→Fin 2→R) (lam mu LA LB : Nat→R)
    (sp : ∀ t,0<s t) (sL : RealConverges s 0)
    (ap : ∀ t i,0<α t i) (bp : ∀ t i,0<β t i)
    (am : ∀ t,finSum (α t)=1) (bm : ∀ t,finSum (β t)=1)
    (wp : ∀ t,0<w t) (up : ∀ t,0<u t)
    (wl : RealConverges w 0) (ul : RealConverges u 0)
    (mix : ∀ t,0<lam t ∧ 0<mu t ∧ lam t+mu t=1)
    (asum : ∀ t,finSum (Θ t)=lam t) (bsum : ∀ t,finSum (Γ t)=mu t)
    (boxA : ∀ t i,0<Θ t i ∧ lam t*α t i≤2*Θ t i ∧ Θ t i≤2*(lam t*α t i))
    (boxB : ∀ t i,0<Γ t i ∧ mu t*β t i≤2*Γ t i ∧ Γ t i≤2*(mu t*β t i))
    (c : R) (cp : 0<c)
    (LA0 : ∀ t,0≤LA t) (LB0 : ∀ t,0≤LB t)
    (NA : ∀ t i,centroidRawProfile (Z t (A i))≤LA t*α t i)
    (NB : ∀ t i,centroidRawProfile (Z t (B i))≤LB t*β t i)
    (rateA : ∀ i,RealConverges (fun t=>s t/(w t*α t i)) 0)
    (rateB : ∀ i,RealConverges (fun t=>s t/(u t*β t i)) 0)
    (lab : RealConverges (fun t=>s t*s t*LA t*finSum (fun i=>α t i*centroidRawProfile (Z t (A i)))) 0)
    (lbb : RealConverges (fun t=>s t*s t*LB t*finSum (fun i=>β t i*centroidRawProfile (Z t (B i)))) 0)
    (ratio : RealConverges (fun t=>w t*(mu t/lam t)/u t) c) :
    let U := fun t=>coordinates (fun i=>Z t (A i)) (α t)
    let V := fun t=>coordinates (fun i=>Z t (B i)) (β t)
    let z := fun t=>compactSiteWeight (fun _ : Fin 1=>Z t E) 0
    let hW := frame.2.2.2.2.2.2.2.1
    let Rm := fun t j=>coordinates (fun i=>Z t (A i)) (Θ t) j+coordinates (fun i=>Z t (B i)) (Γ t) j
    (∃ h,RealConverges (fun t=>w t*u t*(K-dot (U t) (V t))) h) →
    (∃ h,RealConverges (fun t=>w t*z t*(K-dot (U t) (Z t E))) h) →
    (∃ h,RealConverges (fun t=>u t*z t*(K-dot (V t) (Z t E))) h) →
    RealConverges (fun t=>s t*(K-dot (Rm t) (Z t E))) 0 →
    ∀ i,RelativeScoreTail (fun t=>dot (Rm t) (Z t (F i)))
      (fun t=>dot (orthogonalResidual (W t) (hW t) (Rm t)) (Z t (F i))) K := by
  intro U V z hW Rm gapAB gapAE gapBE gapSmall i
  let src := exteriorSites A B E
  let live : Fin 5→Bool := exteriorSites (fun _=>true) (fun _=>true) false
  let X := fun t i=>Z t (src i)
  let ν := fun t=>z t*lam t/w t
  let θ := fun t=>exteriorSites (Θ t) (Γ t) (ν t)
  have zp t : 0<z t := compact_weight_positive _ _
  have νp t : 0<ν t := (dual_positive_quantities_nonzero _ _
    (AwgnFieldToolkit.mul_pos (zp t) (mix t).1) (wp t)).2.2.2
  have sg : ∀ i,good (src i) := exterior_sites_cases _
    (fun i=>by simpa only [src,exteriorSites_A] using ag i)
    (fun i=>by simpa only [src,exteriorSites_B] using bg i)
    (by simpa only [src,exteriorSites_D] using eg)
  have Dsep : ∀ i,i≠exteriorSiteD→src i≠src exteriorSiteD := by
    refine exterior_sites_cases _ ?_ ?_ (fun ne=>False.elim (ne rfl))
    · intro i _;simpa only [src,exteriorSites_A,exteriorSites_D] using ae i
    · intro i _;simpa only [src,exteriorSites_B,exteriorSites_D] using be i
  have dist : ∀ i j,exteriorGroups i≠exteriorGroups j→src i≠src j := by
    refine exterior_sites_cases _ ?_ ?_ ?_
    · intro i
      refine exterior_sites_cases _ (fun j ne=>False.elim (ne (by simp only [exteriorGroups,exteriorSites_A]))) ?_ ?_
      · intro j _;simpa only [src,exteriorSites_A,exteriorSites_B] using ab i j
      · intro _;simpa only [src,exteriorSites_A,exteriorSites_D] using ae i
    · intro i
      refine exterior_sites_cases _ ?_ (fun j ne=>False.elim (ne (by simp only [exteriorGroups,exteriorSites_B]))) ?_
      · intro j _;simpa only [src,exteriorSites_A,exteriorSites_B] using Ne.symm (ab j i)
      · intro _;simpa only [src,exteriorSites_B,exteriorSites_D] using be i
    · refine exterior_sites_cases _ ?_ ?_ (fun ne=>False.elim (ne rfl))
      · intro i _;simpa only [src,exteriorSites_A,exteriorSites_D] using Ne.symm (ae i)
      · intro i _;simpa only [src,exteriorSites_B,exteriorSites_D] using Ne.symm (be i)
  have liveD : ∀ i,live i=false↔i=exteriorSiteD := by
    refine exterior_sites_cases _ ?_ ?_ ?_
    · intro i; simp only [live,exteriorSites_A,Bool.true_eq_false, false_iff]
      intro E
      have I := congrArg (fun j : Fin 5=>j.val) E
      change i.val=4 at I
      omega
    · intro i; simp only [live,exteriorSites_B,Bool.true_eq_false, false_iff]
      intro E
      have I := congrArg (fun j : Fin 5=>j.val) E
      change 2+i.val=4 at I
      omega
    · simp only [live,exteriorSites_D]
  have mass t : finSum (fun i=>if live i then θ t i else 0)=1 := by
    have W : (fun i=>if live i then θ t i else 0)=exteriorSites (Θ t) (Γ t) (0:R) := by
      funext i
      refine exterior_sites_cases (fun i=>(if live i then θ t i else 0)=exteriorSites (Θ t) (Γ t) 0 i) ?_ ?_ ?_ i
      · intro j;simp only [live,θ,exteriorSites_A,ite_true]
      · intro j;simp only [live,θ,exteriorSites_B,ite_true]
      · simp only [live,exteriorSites_D,Bool.false_eq_true,ite_false]
    rw [W,exterior_sites_finSum,asum,bsum,AwgnFieldToolkit.add_zero]
    exact (mix t).2.2
  have Cvx t : coordinates (maskOwnerSource live (X t)) (θ t)=Rm t := by
    have XM : maskOwnerSource live (X t)=exteriorSites (fun i=>Z t (A i)) (fun i=>Z t (B i)) (fun _=>0) := by
      funext i
      refine exterior_sites_cases (fun i=>maskOwnerSource live (X t) i=exteriorSites (fun i=>Z t (A i)) (fun i=>Z t (B i)) (fun _=>0) i) ?_ ?_ ?_ i
      · intro j;simp only [maskOwnerSource,live,X,src,exteriorSites_A,ite_true]
      · intro j;simp only [maskOwnerSource,live,X,src,exteriorSites_B,ite_true]
      · simp only [maskOwnerSource,live,exteriorSites_D,Bool.false_eq_true,ite_false]
    rw [XM,exterior_sites_coordinates]
    funext j
    dsimp [Rm]
    grind only
  have rE : RealConverges (fun t=>w t*(ν t/lam t)/z t) 1 := by
    have W : (fun t=>w t*(ν t/lam t)/z t)=(fun _=>1) := by
      funext t
      have X := AwgnFieldToolkit.div_mul_cancel (a:=z t*lam t) (show w t≠0 by have P:=wp t;grind only)
      have Y := AwgnFieldToolkit.div_mul_cancel (a:=ν t) (show lam t≠0 by have P:=(mix t).1;grind only)
      have Z := AwgnFieldToolkit.div_mul_cancel (a:=w t*(ν t/lam t)) (show z t≠0 by have P:=zp t;grind only)
      change ν t*w t=z t*lam t at X
      have eq : w t*(ν t/lam t)=z t := by grind only
      rw [eq]
      grind only
    rw [W]
    exact limit_const 1
  have cap t i j (ne : exteriorGroups i≠exteriorGroups j) : dot (X t i) (X t j)≤K :=
    frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (sg i) (sg j) (dist i j ne)
  let shr := frame.1
  have fam := eighth_exterior_virtual_owner_scale_family (fun t i=>Z t (A i)) (fun t i=>Z t (B i))
    (fun t=>Z t E) s w u K α β Θ Γ lam mu ν LA LB sp sL ap bp am bm wp up wl ul
    (fun t=>⟨(mix t).1,(mix t).2.1,νp t,(mix t).2.2⟩) asum bsum boxA boxB c 1 cp (by grind only)
    LA0 LB0 NA NB rateA rateB (fun i=>shr _ (ag i)) (fun i=>shr _ (bg i)) (shr _ eg) lab lbb
    (fun t i j ne=>by
      simpa only [X,src,show ∀ t i,Z t (exteriorSites A B E i)=
        exteriorSites (fun j=>Z t (A j)) (fun j=>Z t (B j)) (Z t E) i by
        intro t;exact exterior_sites_cases _ (fun j=>by simp only [exteriorSites_A])
          (fun j=>by simp only [exteriorSites_B]) (by simp only [exteriorSites_D])] using cap t i j ne)
    (fun _=>rfl) ratio rE gapAB gapAE gapBE
  let wt := fun t=>exteriorGroupValues (w t) (u t) (z t)
  let mt := fun t=>exteriorGroupValues (lam t) (mu t) (ν t)
  let lt := fun t=>exteriorGroupValues (LA t) (LB t) (centroidRawProfile (Z t E))
  let Pt := fun t=>exteriorGroupValues (finSum (fun i=>α t i*centroidRawProfile (Z t (A i))))
    (finSum (fun i=>β t i*centroidRawProfile (Z t (B i)))) (centroidRawProfile (Z t E))
  let ref := fun t=>exteriorSites (α t) (β t) 1
  let Gp := fun t=>exteriorGroupValues (U t) (V t) (Z t E)
  let D := fun t i j=>K-dot (Gp t i) (Gp t j)
  have Xeq t i : X t i=exteriorSites (fun j=>Z t (A j)) (fun j=>Z t (B j)) (Z t E) i := by
    refine exterior_sites_cases (fun i=>X t i=exteriorSites (fun j=>Z t (A j)) (fun j=>Z t (B j)) (Z t E) i) (fun j=>?_) (fun j=>?_) ?_ i <;>
      simp only [X,src,exteriorSites_A,exteriorSites_B,exteriorSites_D]
  have fam' : VirtualOwnerScaleFamily exteriorGroups s ref θ (fun t i=>centroidRawProfile (X t i)) wt mt lt Pt D := by
    simp only [Xeq]
    exact fam
  have gap t i j (ne : exteriorGroups i≠exteriorGroups j) :
      (ref t i*ref t j)*(K-dot (X t i) (X t j))≤D t (exteriorGroups i) (exteriorGroups j) := by
    rw [Xeq t i,Xeq t j]
    exact (exterior_group_cross_dominance (fun i=>Z t (A i)) (fun i=>Z t (B i)) (Z t E) (α t) (β t) K
      (fun i=>le_of_lt (ap t i)) (fun i=>le_of_lt (bp t i)) (am t) (bm t)
      (fun i j ne=>by rw [←Xeq,←Xeq];exact cap t i j ne) i j ne).2
  have cov r (no : ∀ j,o r≠src j) : ∃ j,o r=F j :=
    coverage r (fun j=>by simpa only [src,exteriorSites_A] using no (exteriorSiteA j))
      (fun j=>by simpa only [src,exteriorSites_B] using no (exteriorSiteB j))
      (by simpa only [src,exteriorSites_D] using no exteriorSiteD)
  have zRate : RealConverges (fun t=>s t/z t) 0 := by
    have E' : (fun t=>s t/z t)=(fun t=>s t*centroidRawProfile (Z t E)) := by
      funext t
      have H := compact_weight_profile_mass (fun _ : Fin 1=>Z t E) 0
      change z t*centroidRawProfile (Z t E)=1 at H
      have J := AwgnFieldToolkit.div_mul_cancel (a:=s t) (show z t≠0 by have h:=zp t;grind only)
      grind only
    rw [E']
    exact shr _ eg
  have wRatio : RealConverges (fun t=>w t/lam t) 0 := by
    exact fam'.massG 0
  obtain ⟨J,large⟩ := virtual_singleton_weight_eventually_at_least_unit w lam z s ν wp (fun t=>(mix t).1)
    zp sp (fun _=>rfl) wRatio zRate
  let L (Y : Nat→R) (a : R) (h : RealConverges Y a) := convergence_after_common_tail Y a h J
  have famTail : VirtualOwnerScaleFamily exteriorGroups (fun t=>s (t+J)) (fun t=>ref (t+J))
      (fun t=>θ (t+J)) (fun t j=>centroidRawProfile (X (t+J) j)) (fun t=>wt (t+J))
      (fun t=>mt (t+J)) (fun t=>lt (t+J)) (fun t=>Pt (t+J)) (fun t=>D (t+J)) := by
    exact ⟨fun t=>fam'.sp (t+J),fun t=>fam'.ap (t+J),fun t=>fam'.tp (t+J),
      fun j=>L _ _ (fam'.shrWeighted j),fun t=>fam'.wp (t+J),fun t=>fam'.lp (t+J),
      fun t=>fam'.n0 (t+J),fun t=>fam'.L0 (t+J),fun t=>fam'.lo (t+J),fun t=>fam'.hi (t+J),
      fun t=>fam'.nL (t+J),fun t=>fam'.nP (t+J),fun t=>fam'.g0 (t+J),
      fun j=>L _ _ (fam'.small j),fun j=>L _ _ (fam'.smallL j),L _ _ fam'.shrS,
      fun j=>L _ _ (fam'.room j),fun j=>L _ _ (fam'.roomG j),fun j=>L _ _ (fam'.massG j),
      fun j l ne=>by obtain ⟨c,h⟩ := fam'.crossGap j l ne;exact ⟨c,L _ _ h⟩,
      fun j l ne=>by obtain ⟨c,h⟩ := fam'.crossRatio j l ne;exact ⟨c,L _ _ h⟩⟩
  have sf := physical_mixed_frame_tail_shift Z W o good s K H Q C G J frame
  have small : RealConverges (fun t=>s (t+J)*(K-dot (coordinates (maskOwnerSource live (X (t+J))) (θ (t+J)))
      (X (t+J) exteriorSiteD))) 0 := by
    simpa only [Cvx,X,src,exteriorSites_D] using L _ _ gapSmall
  have score := eighth_exterior_dual_finite_raw_relative_from_family (fun t=>W (t+J)) W0
    (fun i j=>L _ _ (WL i j)) (fun t=>Z (t+J)) o good src exteriorGroups sg Dsep dist F f fg fd cov
    (fun i j=>L _ _ (fl i j)) (fun t=>s (t+J)) K H Q C G sf K0 live liveD
    (fun t=>ref (t+J)) (fun t=>θ (t+J)) (fun t=>wt (t+J)) (fun t=>mt (t+J))
    (fun t=>lt (t+J)) (fun t=>Pt (t+J)) (fun t=>D (t+J))
    famTail (fun t i j h=>gap (t+J) i j h) (fun t=>mass (t+J))
    (fun t=>by simpa only [θ,exteriorSites_D] using large t) small i
  have rawScore := relative_score_tail_with_raw_residual_receiver (fun t=>W (t+J)) (fun t=>hW (t+J))
    (fun t=>coordinates (maskOwnerSource live (X (t+J))) (θ (t+J))) (fun t=>Z (t+J) (F i)) K score
  have capF t : dot (Rm t) (Z t (F i))≤K := by
    rw [←Cvx]
    have P := centroid_dot_cap (maskOwnerSource live (X t))
      (fun j=>if live j then θ t j else 0) (Z t (F i)) K (mass t)
      (fun j=>by
        cases h:live j
        · simpa only [h,Bool.false_eq_true,ite_false] using (AwgnFieldToolkit.le_refl : (0:R)≤0)
        · simpa only [h,ite_true] using le_of_lt (fam'.tp t j))
      (fun j=>by
        cases h:live j
        · have Z0 : maskOwnerSource live (X t) j=(fun _ : Fin d=>(0:R)) := by
            simp only [maskOwnerSource,h,Bool.false_eq_true,ite_false]
          rw [Z0,dot_comm,AwgnFieldProjection.dot_zero_right]
          exact K0
        · simpa only [maskOwnerSource,h,ite_true] using frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
            t _ _ (sg j) (fg i) (Ne.symm (fd i j)))
    have Eq : coordinates (maskOwnerSource live (X t)) (θ t)=
        coordinates (maskOwnerSource live (X t)) (fun j=>if live j then θ t j else 0) := by
      funext j
      unfold coordinates
      congr 1
      funext l
      cases h:live l
      · simp only [maskOwnerSource,h,Bool.false_eq_true,ite_false,AwgnFieldToolkit.mul_zero]
      · simp only [h,ite_true]
    rwa [←Eq] at P
  exact relative_score_tail_remove_shift _ _ K J capF (by simpa only [Cvx] using rawScore)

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
