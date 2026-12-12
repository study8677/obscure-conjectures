import AWGNEighthTwoLevelCrossWitness
import AWGNScaledOwnerShrinkConsequences

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot finSum)
open AwgnFieldToolkit (mul_pos le_of_lt mul_nonneg)

set_option maxHeartbeats 2350000 in
theorem eighth_two_level_owner_entry_limits {D : Nat}
    (A B : Nat→Fin 2→Fin D→R) (Y : Nat→Fin D→R)
    (α β Θ Γ Θ' Γ' : Nat→Fin 2→R) (s w u d ξ lam mu nu LA LB : Nat→R) (K : R)
    (sp : ∀ t,0<s t) (sL : RealConverges s 0)
    (ap : ∀ t i,0<α t i) (bp : ∀ t i,0<β t i) (tp : ∀ t i,0<Θ t i) (gp : ∀ t i,0<Γ t i)
    (ta : ∀ t i,0<Θ' t i ∧ Θ t i≤2*Θ' t i ∧ Θ' t i≤2*Θ t i)
    (tb : ∀ t i,0<Γ' t i ∧ Γ t i≤2*Γ' t i ∧ Γ' t i≤2*Γ t i)
    (am : ∀ t,finSum (α t)=1) (bm : ∀ t,finSum (β t)=1)
    (wp : ∀ t,0<w t) (up : ∀ t,0<u t) (dp : ∀ t,0<d t)
    (lp : ∀ t,0<lam t) (mp : ∀ t,0<mu t) (ξp : ∀ t,0<ξ t) (np : ∀ t,0<nu t)
    (boxA : ∀ t i,lam t*α t i≤2*Θ t i ∧ Θ t i≤2*(lam t*α t i))
    (boxB : ∀ t i,mu t*β t i≤2*Γ t i ∧ Γ t i≤2*(mu t*β t i))
    (LA0 : ∀ t,0≤LA t) (LB0 : ∀ t,0≤LB t)
    (NA : ∀ t i,centroidRawProfile (A t i)≤LA t*α t i)
    (NB : ∀ t i,centroidRawProfile (B t i)≤LB t*β t i)
    (lab : RealConverges (fun t=>s t*s t*LA t*finSum (fun i=>α t i*centroidRawProfile (A t i))) 0)
    (lbb : RealConverges (fun t=>s t*s t*LB t*finSum (fun i=>β t i*centroidRawProfile (B t i))) 0)
    (shrD : RealConverges (fun t=>s t*centroidRawProfile (Y t)) 0)
    (rwA : RealConverges (fun t=>s t/w t) 0)
    (ruB : RealConverges (fun t=>s t/u t) 0)
    (rd : RealConverges (fun t=>s t/d t) 0)
    (mA : RealConverges (fun t=>w t/(ξ t*lam t)) 0)
    (mB : RealConverges (fun t=>u t/(ξ t*mu t)) 0)
    (mD : RealConverges (fun t=>d t/nu t) 0) :
    let X := fun t=>exteriorSites (A t) (B t) (Y t)
    let N := fun t i=>centroidRawProfile (X t i)
    let T := fun t=>exteriorSites (fun i=>ξ t*Θ t i) (fun i=>ξ t*Γ t i) (nu t)
    let θ := fun t=>exteriorSites (fun i=>ξ t*Θ' t i) (fun i=>ξ t*Γ' t i) (nu t)
    let gap := fun t i j=>K-dot (X t i) (X t j)
    (∀ i j,exteriorGroups i≠exteriorGroups j→
      OwnerCrossRateWitness s (fun t=>T t i) (fun t=>T t j) (fun t=>gap t i j)) →
    (∀ i j (E : Nat→R) (C : R),0≤C→
      (∀ t,realAbs (E t)≤C*(s t*s t)*N t i*N t j)→
      (i≠j→∀ t,realAbs (E t)≤C*(s t*s t)*gap t i j)→
      RealConverges (fun t=>realAbs (E t)*(θ t j/s t)/(θ t i/s t)) 0) ∧
    (∀ i (E : Nat→R) (C : R),0≤C→
      (∀ t,realAbs (E t)≤C*(s t*s t)*N t i)→
      RealConverges (fun t=>realAbs (E t)/(θ t i/s t)) 0) := by
  intro X N T θ gap witness
  let a := fun t=>exteriorSites (α t) (β t) (1:R)
  let wG := fun t=>exteriorGroupValues (w t) (u t) (d t)
  let mG := fun t=>exteriorGroupValues (ξ t*lam t) (ξ t*mu t) (nu t)
  let L := fun t=>exteriorGroupValues (LA t) (LB t) (centroidRawProfile (Y t))
  let P := fun t=>exteriorGroupValues (finSum (fun i=>α t i*centroidRawProfile (A t i)))
    (finSum (fun i=>β t i*centroidRawProfile (B t i))) (centroidRawProfile (Y t))
  have g0 {X : Type} (a b c : X) : exteriorGroupValues a b c 0=a := rfl
  have g1 {X : Type} (a b c : X) : exteriorGroupValues a b c 1=b := rfl
  have g2 {X : Type} (a b c : X) : exteriorGroupValues a b c 2=c := rfl
  have tPositive t : ∀ i,0<T t i := exterior_sites_cases _
    (fun i=>by simpa only [T,exteriorSites_A] using mul_pos (ξp t) (tp t i))
    (fun i=>by simpa only [T,exteriorSites_B] using mul_pos (ξp t) (gp t i))
    (by simpa only [T,exteriorSites_D] using np t)
  have θPositive t : ∀ i,0<θ t i := exterior_sites_cases _
    (fun i=>by simpa only [θ,exteriorSites_A] using mul_pos (ξp t) (ta t i).1)
    (fun i=>by simpa only [θ,exteriorSites_B] using mul_pos (ξp t) (tb t i).1)
    (by simpa only [θ,exteriorSites_D] using np t)
  have bounds t : ∀ i,T t i≤2*θ t i ∧ θ t i≤2*T t i := by
    refine exterior_sites_cases _ ?_ ?_ ?_
    · intro i
      have L := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (ta t i).2.1 (le_of_lt (ξp t))
      have U := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (ta t i).2.2 (le_of_lt (ξp t))
      simp only [T,θ,exteriorSites_A]
      constructor <;> grind only
    · intro i
      have L := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (tb t i).2.1 (le_of_lt (ξp t))
      have U := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (tb t i).2.2 (le_of_lt (ξp t))
      simp only [T,θ,exteriorSites_B]
      constructor <;> grind only
    · simp only [T,θ,exteriorSites_D]
      have H:=np t
      constructor <;> grind only
  have box t : ∀ i,mG t (exteriorGroups i)*a t i≤2*T t i ∧ T t i≤2*(mG t (exteriorGroups i)*a t i) := by
    refine exterior_sites_cases _ ?_ ?_ ?_
    · intro i
      have L := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (boxA t i).1 (le_of_lt (ξp t))
      have U := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (boxA t i).2 (le_of_lt (ξp t))
      simp only [T,a,mG,exteriorGroups,exteriorSites_A,g0]
      constructor <;> grind only
    · intro i
      have L := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (boxB t i).1 (le_of_lt (ξp t))
      have U := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (boxB t i).2 (le_of_lt (ξp t))
      simp only [T,a,mG,exteriorGroups,exteriorSites_B,g1]
      constructor <;> grind only
    · simp only [T,a,mG,exteriorGroups,exteriorSites_D,g2]
      have H:=np t
      constructor <;> grind only
  have roomD : RealConverges (fun t=>s t*s t*centroidRawProfile (Y t)) 0 := by
    have H := limit_mul _ _ _ _ sL shrD
    have E : (fun t=>s t*(s t*centroidRawProfile (Y t)))=(fun t=>s t*s t*centroidRawProfile (Y t)) := by funext t;grind only
    rwa [E,AwgnFieldToolkit.zero_mul] at H
  have smallD : RealConverges (fun t=>s t*s t*centroidRawProfile (Y t)*centroidRawProfile (Y t)) 0 := by
    have H := limit_mul _ _ _ _ shrD shrD
    have E : (fun t=>s t*centroidRawProfile (Y t)*(s t*centroidRawProfile (Y t)))=
      (fun t=>s t*s t*centroidRawProfile (Y t)*centroidRawProfile (Y t)) := by funext t;grind only
    rwa [E,AwgnFieldToolkit.zero_mul] at H
  have np1 (y : Fin D→R) : 1≤centroidRawProfile y := site_profile_ge_one (fun _ : Fin 1=>y) 0
  have sa := normal_owner_mean_controls_majorant s LA α (fun t i=>centroidRawProfile (A t i))
    (fun t=>le_of_lt (sp t)) (fun t i=>le_of_lt (ap t i)) am (fun t i=>np1 _) LA0 lab
  have sb := normal_owner_mean_controls_majorant s LB β (fun t i=>centroidRawProfile (B t i))
    (fun t=>le_of_lt (sp t)) (fun t i=>le_of_lt (bp t i)) bm (fun t i=>np1 _) LB0 lbb
  have nmaj t : ∀ i,N t i≤L t (exteriorGroups i)*a t i := by
    refine exterior_sites_cases _ ?_ ?_ ?_
    · intro i;simpa only [a,N,X,L,exteriorGroups,exteriorSites_A,g0] using NA t i
    · intro i;simpa only [a,N,X,L,exteriorGroups,exteriorSites_B,g1] using NB t i
    · simp only [a,N,X,L,exteriorGroups,exteriorSites_D,g2,Lean.Grind.Semiring.mul_one]
      exact AwgnFieldToolkit.le_refl
  have nterm t : ∀ i,a t i*N t i≤P t (exteriorGroups i) := by
    refine exterior_sites_cases _ ?_ ?_ ?_
    · intro i
      simp only [a,N,X,P,exteriorGroups,exteriorSites_A,g0]
      exact nonnegative_finSum_term_le _ (fun j=>mul_nonneg (le_of_lt (ap t j)) (centroid_raw_profile_nonneg _)) i
    · intro i
      simp only [a,N,X,P,exteriorGroups,exteriorSites_B,g1]
      exact nonnegative_finSum_term_le _ (fun j=>mul_nonneg (le_of_lt (bp t j)) (centroid_raw_profile_nonneg _)) i
    · simp only [a,N,X,P,exteriorGroups,exteriorSites_D,g2,Lean.Grind.Semiring.one_mul]
      exact AwgnFieldToolkit.le_refl
  exact nested_owner_ordered_entry_limits exteriorGroups s θ T N a wG mG L P gap sp θPositive tPositive bounds
    (fun t=>exterior_sites_cases (fun i=>0<a t i)
      (fun i=>by simpa only [a,exteriorSites_A] using ap t i)
      (fun i=>by simpa only [a,exteriorSites_B] using bp t i)
      (by simp only [a,exteriorSites_D];grind only))
    (fun t=>exterior_groups_cases (fun i=>0<wG t i) (wp t) (up t) (dp t))
    (fun t=>exterior_groups_cases (fun i=>0<mG t i) (mul_pos (ξp t) (lp t)) (mul_pos (ξp t) (mp t)) (np t))
    (fun _ _=>centroid_raw_profile_nonneg _)
    (fun t=>exterior_groups_cases (fun i=>0≤L t i) (LA0 t) (LB0 t) (centroid_raw_profile_nonneg _))
    box nmaj nterm
    (exterior_groups_cases (fun i=>RealConverges (fun t=>s t*s t*L t i*P t i) 0) lab lbb smallD)
    (exterior_groups_cases (fun i=>RealConverges (fun t=>s t*s t*L t i) 0) sa sb roomD)
    (exterior_groups_cases (fun i=>RealConverges (fun t=>s t/wG t i) 0) rwA ruB rd)
    (exterior_groups_cases (fun i=>RealConverges (fun t=>wG t i/mG t i) 0) mA mB mD) witness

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
