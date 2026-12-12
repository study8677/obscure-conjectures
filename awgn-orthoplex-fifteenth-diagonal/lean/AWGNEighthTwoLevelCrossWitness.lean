import AWGNSymmetricCrossOwnerWitness
import AWGNEighthExteriorFamilyRates

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum)
open AwgnFieldToolkit (mul_pos le_of_lt div_mul_cancel)

set_option maxHeartbeats 2750000 in
theorem eighth_two_level_cross_witness {D : Nat}
    (A B : Nat→Fin 2→Fin D→R) (Y : Nat→Fin D→R)
    (α β Θ Γ : Nat→Fin 2→R) (s w u k d ξ lam mu nu : Nat→R) (K : R)
    (K0 : 0≤K)
    (ap : ∀ t i,0<α t i) (bp : ∀ t i,0<β t i) (tp : ∀ t i,0<Θ t i) (gp : ∀ t i,0<Γ t i)
    (am : ∀ t,finSum (α t)=1) (bm : ∀ t,finSum (β t)=1)
    (mass : ∀ t,finSum (Θ t)+finSum (Γ t)=1)
    (wp : ∀ t,0<w t) (up : ∀ t,0<u t) (kp : ∀ t,0<k t) (dp : ∀ t,0<d t)
    (lp : ∀ t,0<lam t) (mp : ∀ t,0<mu t) (ξp : ∀ t,0<ξ t) (np : ∀ t,0<nu t)
    (boxA : ∀ t i,lam t*α t i≤2*Θ t i ∧ Θ t i≤2*(lam t*α t i))
    (boxB : ∀ t i,mu t*β t i≤2*Γ t i ∧ Γ t i≤2*(mu t*β t i))
    (rwA : ∀ i,RealConverges (fun t=>s t/(w t*α t i)) 0)
    (ruB : ∀ i,RealConverges (fun t=>s t/(u t*β t i)) 0)
    (rkA : ∀ i,RealConverges (fun t=>s t/(k t*Θ t i)) 0)
    (rkB : ∀ i,RealConverges (fun t=>s t/(k t*Γ t i)) 0)
    (rd : RealConverges (fun t=>s t/d t) 0)
    (c e gAB gMD : R) (cp : 0<c) (ep : 0<e)
    (rAB : RealConverges (fun t=>w t*(mu t/lam t)/u t) c)
    (rMD : RealConverges (fun t=>k t*(nu t/ξ t)/d t) e) :
    let X := fun t=>exteriorSites (A t) (B t) (Y t)
    let U := fun t=>coordinates (A t) (α t)
    let V := fun t=>coordinates (B t) (β t)
    let M := fun t j=>coordinates (A t) (Θ t) j+coordinates (B t) (Γ t) j
    let T := fun t=>exteriorSites (fun i=>ξ t*Θ t i) (fun i=>ξ t*Γ t i) (nu t)
    (∀ t i j,exteriorGroups i≠exteriorGroups j→dot (X t i) (X t j)≤K) →
    RealConverges (fun t=>w t*u t*(K-dot (U t) (V t))) gAB →
    RealConverges (fun t=>k t*d t*(K-dot (M t) (Y t))) gMD →
    ∀ i j,exteriorGroups i≠exteriorGroups j→
      OwnerCrossRateWitness s (fun t=>T t i) (fun t=>T t j) (fun t=>K-dot (X t i) (X t j)) := by
  intro X U V M T cap glAB glMD
  have ab t i j : dot (A t i) (B t j)≤K := by
    simpa only [X,exteriorSites_A,exteriorSites_B] using cap t (exteriorSiteA i) (exteriorSiteB j)
      (by simp only [exteriorGroups,exteriorSites_A,exteriorSites_B];decide)
  have ay t i : dot (A t i) (Y t)≤K := by
    simpa only [X,exteriorSites_A,exteriorSites_D] using cap t (exteriorSiteA i) exteriorSiteD
      (by simp only [exteriorGroups,exteriorSites_A,exteriorSites_D];decide)
  have by' t i : dot (B t i) (Y t)≤K := by
    simpa only [X,exteriorSites_B,exteriorSites_D] using cap t (exteriorSiteB i) exteriorSiteD
      (by simp only [exteriorGroups,exteriorSites_B,exteriorSites_D];decide)
  have cc := mass_normalized_pair_rate_invariant w u lam mu ξ ξp lp c rAB
  have crossAB i j := owner_cross_rate_witness_both s (fun t=>ξ t*Θ t i) (fun t=>ξ t*Γ t j)
    (fun t=>K-dot (A t i) (B t j)) (fun t=>α t i) (fun t=>β t j) w u
    (fun t=>ξ t*lam t) (fun t=>ξ t*mu t) (fun t=>K-dot (U t) (V t)) gAB c
    (fun t=>⟨ap t i,bp t j,wp t,up t,mul_pos (ξp t) (lp t),mul_pos (ξp t) (mp t)⟩)
    (fun t=>by have H:=(boxA t i).1; have J:=AwgnFieldToolkit.mul_le_mul_of_nonneg_left H (le_of_lt (ξp t));grind only)
    (fun t=>by have H:=(boxB t j).1; have J:=AwgnFieldToolkit.mul_le_mul_of_nonneg_left H (le_of_lt (ξp t));grind only)
    (fun t=>by have H:=(boxA t i).2; have J:=AwgnFieldToolkit.mul_le_mul_of_nonneg_left H (le_of_lt (ξp t));grind only)
    (fun t=>by have H:=(boxB t j).2; have J:=AwgnFieldToolkit.mul_le_mul_of_nonneg_left H (le_of_lt (ξp t));grind only)
    (fun t=>by
      have h := weighted_centroid_deficit_dominates_individual (A t) (B t) (α t) (β t) K
        (fun i=>le_of_lt (ap t i)) (fun i=>le_of_lt (bp t i)) (am t) (bm t) (ab t)
      exact ⟨h.1,h.2 i j⟩) glAB cp cc (rwA i) (ruB j)
  let Z := fun t=>exteriorSites (A t) (B t) (fun _=>0)
  let H := fun t=>exteriorSites (Θ t) (Γ t) (0:R)
  have mc t : coordinates (Z t) (H t)=M t := by
    rw [show coordinates (Z t) (H t)=(fun j=>coordinates (A t) (Θ t) j+
      coordinates (B t) (Γ t) j+(0:R)*0) from exterior_sites_coordinates ..]
    simp only [AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero,M]
  have hc t : finSum (H t)=1 := by
    change finSum (exteriorSites (Θ t) (Γ t) 0)=1
    rw [exterior_sites_finSum,AwgnFieldToolkit.add_zero,mass]
  have h0 t : ∀ i,0≤H t i := by
    refine exterior_sites_cases _ ?_ ?_ ?_
    · intro i;simpa only [H,exteriorSites_A] using le_of_lt (tp t i)
    · intro i;simpa only [H,exteriorSites_B] using le_of_lt (gp t i)
    · simp only [H,exteriorSites_D];exact AwgnFieldToolkit.le_refl
  have capMD t : ∀ i,dot (Z t i) (Y t)≤K := by
    refine exterior_sites_cases _ ?_ ?_ ?_
    · intro i;simpa only [Z,exteriorSites_A] using ay t i
    · intro i;simpa only [Z,exteriorSites_B] using by' t i
    · simp only [Z,exteriorSites_D]
      rw [dot_comm,AwgnFieldProjection.dot_zero_right]
      exact K0
  have G0 t : 0≤K-dot (M t) (Y t) := by
    rw [←mc]
    have h := centroid_dot_cap (Z t) (H t) (Y t) K (hc t) (h0 t) (capMD t)
    grind only
  have gap t i : H t i*(K-dot (Z t i) (Y t))≤K-dot (M t) (Y t) := by
    rw [←mc]
    exact (actual_convex_deficit_budget _ _ _ K (h0 t) (hc t) (capMD t)).2 i
  have outer (a : Nat→R) (G : Nat→Fin D→R) (apos : ∀ t,0<a t)
      (S : ∀ t,a t*(K-dot (G t) (Y t))≤K-dot (M t) (Y t))
      (rr : RealConverges (fun t=>s t/(k t*a t)) 0) :
      OwnerCrossRateWitness s (fun t=>ξ t*a t) nu (fun t=>K-dot (G t) (Y t)) ∧
      OwnerCrossRateWitness s nu (fun t=>ξ t*a t) (fun t=>K-dot (G t) (Y t)) := by
    exact owner_cross_rate_witness_both s (fun t=>ξ t*a t) nu (fun t=>K-dot (G t) (Y t))
      a (fun _=>1) k d ξ nu (fun t=>K-dot (M t) (Y t)) gMD e
      (fun t=>⟨apos t,by grind only,kp t,dp t,ξp t,np t⟩)
      (fun t=>by have H:=mul_pos (ξp t) (apos t);grind only)
      (fun t=>by have H:=np t;grind only)
      (fun t=>by have H:=mul_pos (ξp t) (apos t);grind only)
      (fun t=>by have H:=np t;grind only)
      (fun t=>⟨G0 t,by simpa only [Lean.Grind.Semiring.mul_one] using S t⟩)
      glMD ep rMD rr (by simpa only [Lean.Grind.Semiring.mul_one] using rd)
  have crossAY i := outer (fun t=>Θ t i) (fun t=>A t i) (fun t=>tp t i)
    (fun t=>by simpa only [H,Z,exteriorSites_A] using gap t (exteriorSiteA i)) (rkA i)
  have crossBY i := outer (fun t=>Γ t i) (fun t=>B t i) (fun t=>gp t i)
    (fun t=>by simpa only [H,Z,exteriorSites_B] using gap t (exteriorSiteB i)) (rkB i)
  intro i j
  let R0 := fun i j=>OwnerCrossRateWitness s (fun t=>T t i) (fun t=>T t j) (fun t=>K-dot (X t i) (X t j))
  change exteriorGroups i≠exteriorGroups j→R0 i j
  refine exterior_sites_cases (fun i=>exteriorGroups i≠exteriorGroups j→R0 i j) ?_ ?_ ?_ i
  · intro a
    refine exterior_sites_cases (fun j=>exteriorGroups (exteriorSiteA a)≠exteriorGroups j→R0 (exteriorSiteA a) j) ?_ ?_ ?_ j
    · intro b ne;exact False.elim (ne (by simp only [exteriorGroups,exteriorSites_A]))
    · intro b _;simpa only [R0,T,X,exteriorSites_A,exteriorSites_B] using (crossAB a b).1
    · intro _;simpa only [R0,T,X,exteriorSites_A,exteriorSites_D] using (crossAY a).1
  · intro b
    refine exterior_sites_cases (fun j=>exteriorGroups (exteriorSiteB b)≠exteriorGroups j→R0 (exteriorSiteB b) j) ?_ ?_ ?_ j
    · intro a _;simpa only [R0,T,X,exteriorSites_A,exteriorSites_B,show ∀ t,dot (B t b) (A t a)=dot (A t a) (B t b) from fun _=>dot_comm _ _] using (crossAB a b).2
    · intro a ne;exact False.elim (ne (by simp only [exteriorGroups,exteriorSites_B]))
    · intro _;simpa only [R0,T,X,exteriorSites_B,exteriorSites_D] using (crossBY b).1
  · refine exterior_sites_cases (fun j=>exteriorGroups exteriorSiteD≠exteriorGroups j→R0 exteriorSiteD j) ?_ ?_ ?_ j
    · intro a _;simpa only [R0,T,X,exteriorSites_A,exteriorSites_D,show ∀ t,dot (Y t) (A t a)=dot (A t a) (Y t) from fun _=>dot_comm _ _] using (crossAY a).2
    · intro b _;simpa only [R0,T,X,exteriorSites_B,exteriorSites_D,show ∀ t,dot (Y t) (B t b)=dot (B t b) (Y t) from fun _=>dot_comm _ _] using (crossBY b).2
    · exact fun ne=>False.elim (ne rfl)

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
