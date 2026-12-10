import AWGNEighthExteriorFamilyRates
import AWGNPhysicalVirtualOwnerProjection
import AWGNThreeOwnerVirtualMassRatioLimits

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_pos)

set_option maxHeartbeats 2900000 in
theorem eighth_exterior_virtual_owner_scale_family {d : Nat}
    (A B : Nat→Fin 2→Fin d→R) (D : Nat→Fin d→R)
    (s w u : Nat→R) (K : R) (α β Θ Γ : Nat→Fin 2→R) (lam mu nu LA LB : Nat→R)
    (sp : ∀ t,0<s t) (sL : RealConverges s 0)
    (ap : ∀ t i,0<α t i) (bp : ∀ t i,0<β t i)
    (am : ∀ t,finSum (α t)=1) (bm : ∀ t,finSum (β t)=1)
    (wp : ∀ t,0<w t) (up : ∀ t,0<u t)
    (wl : RealConverges w 0) (ul : RealConverges u 0)
    (mix : ∀ t,0<lam t ∧ 0<mu t ∧ 0<nu t ∧ lam t+mu t=1)
    (asum : ∀ t,finSum (Θ t)=lam t) (bsum : ∀ t,finSum (Γ t)=mu t)
    (boxA : ∀ t i,0<Θ t i ∧ lam t*α t i≤2*Θ t i ∧ Θ t i≤2*(lam t*α t i))
    (boxB : ∀ t i,0<Γ t i ∧ mu t*β t i≤2*Γ t i ∧ Γ t i≤2*(mu t*β t i))
    (c e : R) (cp : 0<c) (ep : 0<e)
    (LA0 : ∀ t,0≤LA t) (LB0 : ∀ t,0≤LB t)
    (NA : ∀ t i,centroidRawProfile (A t i)≤LA t*α t i)
    (NB : ∀ t i,centroidRawProfile (B t i)≤LB t*β t i)
    (rateA : ∀ i,RealConverges (fun t=>s t/(w t*α t i)) 0)
    (rateB : ∀ i,RealConverges (fun t=>s t/(u t*β t i)) 0)
    (shrA : ∀ i,RealConverges (fun t=>s t*centroidRawProfile (A t i)) 0)
    (shrB : ∀ i,RealConverges (fun t=>s t*centroidRawProfile (B t i)) 0)
    (shrD : RealConverges (fun t=>s t*centroidRawProfile (D t)) 0)
    (lab : RealConverges (fun t=>s t*s t*LA t*finSum (fun i=>α t i*centroidRawProfile (A t i))) 0)
    (lbb : RealConverges (fun t=>s t*s t*LB t*finSum (fun i=>β t i*centroidRawProfile (B t i))) 0)
    (cap : ∀ t i j,exteriorGroups i≠exteriorGroups j→
      dot (exteriorSites (A t) (B t) (D t) i) (exteriorSites (A t) (B t) (D t) j)≤K) :
    let z := fun t=>compactSiteWeight (fun _ : Fin 1=>D t) 0
    let g := exteriorGroups
    let U := fun t=>coordinates (A t) (α t)
    let V := fun t=>coordinates (B t) (β t)
    let f := fun t=>exteriorGroupValues (U t) (V t) (D t)
    let gap := fun t i j=>K-dot (f t i) (f t j)
    let X := fun t=>exteriorSites (A t) (B t) (D t)
    let N := fun t i=>centroidRawProfile (X t i)
    let ref := fun t=>exteriorSites (α t) (β t) 1
    let θ := fun t=>exteriorSites (Θ t) (Γ t) (nu t)
    let wt := fun t=>exteriorGroupValues (w t) (u t) (z t)
    let mt := fun t=>exteriorGroupValues (lam t) (mu t) (nu t)
    let lt := fun t=>exteriorGroupValues (LA t) (LB t) (centroidRawProfile (D t))
    let Pt := fun t=>exteriorGroupValues (finSum (fun i=>α t i*centroidRawProfile (A t i)))
      (finSum (fun i=>β t i*centroidRawProfile (B t i))) (centroidRawProfile (D t))
    (∀ t,nu t=z t*lam t/w t) →
    RealConverges (fun t=>w t*(mu t/lam t)/u t) c →
    RealConverges (fun t=>w t*(nu t/lam t)/z t) e →
    (∃ h,RealConverges (fun t=>w t*u t*(K-dot (U t) (V t))) h) →
    (∃ h,RealConverges (fun t=>w t*z t*(K-dot (U t) (D t))) h) →
    (∃ h,RealConverges (fun t=>u t*z t*(K-dot (V t) (D t))) h) →
    VirtualOwnerScaleFamily g s ref θ N wt mt lt Pt gap := by
  intro z g U V f gap X N ref θ wt mtg lt Pt nuE rAB rAD dAB dAD dBD
  have zp t : 0<z t := compact_weight_positive _ _
  obtain ⟨rBA,rDA,rBD,rDB,sA,sB,sD⟩ := three_owner_virtual_mass_ratio_limits w u z lam mu nu c e
    wp up zp (fun t=>(mix t).1) (fun t=>(mix t).2.1) (fun t=>(mix t).2.2.1)
    (fun t=>(mix t).2.2.2) wl ul cp ep rAB rAD
  have shape (t : Nat) := exterior_group_cross_dominance (A t) (B t) (D t) (α t) (β t) K
    (fun i=>le_of_lt (ap t i)) (fun i=>le_of_lt (bp t i)) (am t) (bm t) (cap t)
  have zRate : RealConverges (fun t=>s t/z t) 0 := by
    have E : (fun t=>s t/z t)=(fun t=>s t*centroidRawProfile (D t)) := by
      funext t
      have H : z t*centroidRawProfile (D t)=1 := compact_weight_profile_mass _ _
      have J := AwgnFieldToolkit.div_mul_cancel (a:=s t) (show z t≠0 by have P:=zp t;grind only)
      grind only
    rwa [E]
  have shrinkD2 : RealConverges (fun t=>s t*s t*centroidRawProfile (D t)*centroidRawProfile (D t)) 0 := by
    have H := limit_mul _ _ _ _ shrD shrD
    have E : (fun t=>s t*centroidRawProfile (D t)*(s t*centroidRawProfile (D t)))=
        (fun t=>s t*s t*centroidRawProfile (D t)*centroidRawProfile (D t)) := by funext t;grind only
    rwa [E,AwgnFieldToolkit.zero_mul] at H
  have shrinkD1 : RealConverges (fun t=>s t*s t*centroidRawProfile (D t)) 0 := by
    have H := limit_mul _ _ _ _ sL shrD
    have E : (fun t=>s t*(s t*centroidRawProfile (D t)))=
        (fun t=>s t*s t*centroidRawProfile (D t)) := by funext t;grind only
    rwa [E,AwgnFieldToolkit.zero_mul] at H
  have np (y : Fin d→R) : 1≤centroidRawProfile y := site_profile_ge_one (fun _ : Fin 1=>y) 0
  have sa := normal_owner_mean_controls_majorant s LA α (fun t i=>centroidRawProfile (A t i))
    (fun t=>le_of_lt (sp t)) (fun t i=>le_of_lt (ap t i)) am (fun t i=>np _) LA0 lab
  have sb := normal_owner_mean_controls_majorant s LB β (fun t i=>centroidRawProfile (B t i))
    (fun t=>le_of_lt (sp t)) (fun t i=>le_of_lt (bp t i)) bm (fun t i=>np _) LB0 lbb
  have termA t i : α t i*centroidRawProfile (A t i)≤
      finSum (fun i=>α t i*centroidRawProfile (A t i)) := nonnegative_finSum_term_le _
      (fun j=>mul_nonneg (le_of_lt (ap t j)) (centroid_raw_profile_nonneg _)) i
  have termB t i : β t i*centroidRawProfile (B t i)≤
      finSum (fun i=>β t i*centroidRawProfile (B t i)) := nonnegative_finSum_term_le _
      (fun j=>mul_nonneg (le_of_lt (bp t j)) (centroid_raw_profile_nonneg _)) i
  have wa := normal_owner_rate_above_convex_atom s w (fun t=>α t 0) wp (fun t=>ap t 0)
    (fun t=>by have H:=nonnegative_finSum_term_le (α t) (fun j=>le_of_lt (ap t j)) 0;rwa [am] at H) (rateA 0)
  have wb := normal_owner_rate_above_convex_atom s u (fun t=>β t 0) up (fun t=>bp t 0)
    (fun t=>by have H:=nonnegative_finSum_term_le (β t) (fun j=>le_of_lt (bp t j)) 0;rwa [bm] at H) (rateB 0)
  have g0 {Y : Type} (a b c : Y) : exteriorGroupValues a b c 0=a := rfl
  have g1 {Y : Type} (a b c : Y) : exteriorGroupValues a b c 1=b := rfl
  have g2 {Y : Type} (a b c : Y) : exteriorGroupValues a b c 2=c := rfl
  have boundedA t i : Θ t i≤1 := by
    have W := nonnegative_finSum_term_le (Θ t) (fun j=>le_of_lt (boxA t j).1) i
    rw [asum] at W
    have P := (mix t).2.1
    have R := (mix t).2.2.2
    grind only
  have boundedB t i : Γ t i≤1 := by
    have W := nonnegative_finSum_term_le (Γ t) (fun j=>le_of_lt (boxB t j).1) i
    rw [bsum] at W
    have P := (mix t).1
    have R := (mix t).2.2.2
    grind only
  have BoundedWeight (N T : Nat→R) (l : RealConverges N 0) (N0 : ∀ t,0≤N t)
      (T0 : ∀ t,0≤T t) (T1 : ∀ t,T t≤1) : RealConverges (fun t=>N t*T t) 0 := by
    apply scaled_bound_limit_zero _ _ l (fun t=>mul_nonneg (N0 t) (T0 t))
    intro t
    have S := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (T1 t) (N0 t)
    grind only
  have shrinkDWeighted : RealConverges (fun t=>s t*centroidRawProfile (D t)*nu t) 0 := by
    have E : (fun t=>s t*centroidRawProfile (D t)*nu t)=(fun t=>s t/w t*lam t) := by
      funext t
      rw [nuE t]
      have M : z t*centroidRawProfile (D t)=1 := compact_weight_profile_mass _ _
      grind only
    rw [E]
    apply BoundedWeight (fun t=>s t/w t) lam wa
    · intro t
      exact le_of_lt (dual_positive_quantities_nonzero _ _ (sp t) (wp t)).2.2.2
    · exact fun t=>le_of_lt (mix t).1
    · intro t;have X := (mix t).2.1; have E := (mix t).2.2.2;grind only
  refine ⟨sp,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,sL,?_,?_,?_,?_,?_⟩
  · intro t
    exact exterior_sites_cases _ (fun i=>by simpa only [ref,exteriorSites_A] using ap t i)
      (fun i=>by simpa only [ref,exteriorSites_B] using bp t i)
      (by simp only [ref,exteriorSites_D];grind only)
  · intro t
    exact exterior_sites_cases _ (fun i=>by simpa only [θ,exteriorSites_A] using (boxA t i).1)
      (fun i=>by simpa only [θ,exteriorSites_B] using (boxB t i).1)
      (by simpa only [θ,exteriorSites_D] using (mix t).2.2.1)
  · refine exterior_sites_cases (fun i=>RealConverges (fun t=>s t*N t i*θ t i) 0) ?_ ?_ ?_
    · intro i
      simpa only [N,X,θ,exteriorSites_A] using BoundedWeight _ _ (shrA i)
        (fun t=>mul_nonneg (le_of_lt (sp t)) (centroid_raw_profile_nonneg _))
        (fun t=>le_of_lt (boxA t i).1) (fun t=>boundedA t i)
    · intro i
      simpa only [N,X,θ,exteriorSites_B] using BoundedWeight _ _ (shrB i)
        (fun t=>mul_nonneg (le_of_lt (sp t)) (centroid_raw_profile_nonneg _))
        (fun t=>le_of_lt (boxB t i).1) (fun t=>boundedB t i)
    · simpa only [N,X,θ,exteriorSites_D] using shrinkDWeighted
  · intro t
    exact exterior_groups_cases (fun G=>0<wt t G) (wp t) (up t) (zp t)
  · intro t
    exact exterior_groups_cases (fun G=>0<mtg t G) (mix t).1 (mix t).2.1 (mix t).2.2.1
  · exact fun t i=>centroid_raw_profile_nonneg _
  · intro t
    exact exterior_groups_cases (fun G=>0≤lt t G) (LA0 t) (LB0 t) (centroid_raw_profile_nonneg _)
  · intro t
    refine exterior_sites_cases (fun i=>mtg t (g i)*ref t i≤2*θ t i) ?_ ?_ ?_
    · intro i
      simpa only [g,exteriorGroups,ref,θ,mtg,g0,g1,g2,exteriorSites_A] using (boxA t i).2.1
    · intro i
      simpa only [g,exteriorGroups,ref,θ,mtg,g0,g1,g2,exteriorSites_B] using (boxB t i).2.1
    · simp only [g,exteriorGroups,ref,θ,mtg,g2,exteriorSites_D]
      change nu t*1≤2*nu t
      have H := (mix t).2.2.1
      grind only
  · intro t
    refine exterior_sites_cases (fun i=>θ t i≤2*(mtg t (g i)*ref t i)) ?_ ?_ ?_
    · intro i
      simpa only [g,exteriorGroups,ref,θ,mtg,g0,g1,g2,exteriorSites_A] using (boxA t i).2.2
    · intro i
      simpa only [g,exteriorGroups,ref,θ,mtg,g0,g1,g2,exteriorSites_B] using (boxB t i).2.2
    · simp only [g,exteriorGroups,ref,θ,mtg,g2,exteriorSites_D]
      change nu t≤2*(nu t*1)
      have H := (mix t).2.2.1
      grind only
  · intro t
    refine exterior_sites_cases (fun i=>N t i≤lt t (g i)*ref t i) ?_ ?_ ?_
    · intro i;simpa only [N,X,g,exteriorGroups,ref,lt,Pt,g0,g1,g2,exteriorSites_A] using NA t i
    · intro i;simpa only [N,X,g,exteriorGroups,ref,lt,Pt,g0,g1,g2,exteriorSites_B] using NB t i
    · simp only [N,X,g,exteriorGroups,ref,lt,g2,exteriorSites_D]
      change centroidRawProfile (D t)≤centroidRawProfile (D t)*1
      grind only
  · intro t
    refine exterior_sites_cases (fun i=>ref t i*N t i≤Pt t (g i)) ?_ ?_ ?_
    · intro i;simpa only [N,X,g,exteriorGroups,ref,lt,Pt,g0,g1,g2,exteriorSites_A] using termA t i
    · intro i;simpa only [N,X,g,exteriorGroups,ref,lt,Pt,g0,g1,g2,exteriorSites_B] using termB t i
    · simp only [N,X,g,exteriorGroups,ref,Pt,g2,exteriorSites_D]
      change (1:R)*centroidRawProfile (D t)≤centroidRawProfile (D t)
      grind only
  · exact fun t i j ne=>(shape t i j ne).1
  · exact exterior_groups_cases (fun G=>RealConverges (fun t=>s t*s t*lt t G*Pt t G) 0) lab lbb shrinkD2
  · exact exterior_groups_cases (fun G=>RealConverges (fun t=>s t*s t*lt t G) 0) sa sb shrinkD1
  · refine exterior_sites_cases (fun i=>RealConverges (fun t=>s t/(wt t (g i)*ref t i)) 0) ?_ ?_ ?_
    · intro i;simpa only [g,exteriorGroups,ref,wt,g0,g1,g2,exteriorSites_A] using rateA i
    · intro i;simpa only [g,exteriorGroups,ref,wt,g0,g1,g2,exteriorSites_B] using rateB i
    · simpa only [g,exteriorGroups,ref,wt,g0,g1,g2,exteriorSites_D,Lean.Grind.Semiring.mul_one] using zRate
  · exact exterior_groups_cases (fun G=>RealConverges (fun t=>s t/wt t G) 0) wa wb zRate
  · exact exterior_groups_cases (fun G=>RealConverges (fun t=>wt t G/mtg t G) 0) sA sB sD
  · apply exterior_group_pair_cases
    · exact dAB
    · exact dAD
    · obtain ⟨p,l⟩ := dAB
      refine ⟨p,?_⟩
      have e : (fun t=>wt t 1*wt t 0*gap t 1 0)=(fun t=>w t*u t*(K-dot (U t) (V t))) := by
        funext t;change u t*w t*(K-dot (V t) (U t))=_;rw [dot_comm];grind only
      rwa [e]
    · exact dBD
    · obtain ⟨p,l⟩ := dAD
      refine ⟨p,?_⟩
      have e : (fun t=>wt t 2*wt t 0*gap t 2 0)=(fun t=>w t*z t*(K-dot (U t) (D t))) := by
        funext t;change z t*w t*(K-dot (D t) (U t))=_;rw [dot_comm];grind only
      rwa [e]
    · obtain ⟨p,l⟩ := dBD
      refine ⟨p,?_⟩
      have e : (fun t=>wt t 2*wt t 1*gap t 2 1)=(fun t=>u t*z t*(K-dot (V t) (D t))) := by
        funext t;change z t*u t*(K-dot (D t) (V t))=_;rw [dot_comm];grind only
      rwa [e]
  · exact exterior_group_pair_cases _ ⟨c,rAB⟩ ⟨e,rAD⟩ ⟨1/c,rBA⟩ ⟨e/c,rBD⟩ ⟨1/e,rDA⟩ ⟨c/e,rDB⟩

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
