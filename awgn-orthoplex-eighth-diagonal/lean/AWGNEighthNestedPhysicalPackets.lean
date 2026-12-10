import AWGNNestedRefinedPhysicalRoom
import AWGNEighthNestedPhysicalFrameScores

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum)
open AwgnFieldToolkit (le_of_lt mul_pos mul_nonneg)

set_option maxHeartbeats 8500000 in
theorem eighth_nested_physical_packets {d : Nat}
    (A B : Nat→Fin 2→Fin d→R) (D : Nat→Fin d→R)
    (NA NB : Nat→Fin 2→R) (ND LA LB : Nat→R)
    (α β Θ : Nat→Fin 2→R) (s w lam z μ κ u r : Nat→R)
    (K Dold Dfine cOld cNew : R)
    (sp : ∀ t,0<s t) (wp : ∀ t,0<w t) (lp : ∀ t,0<lam t) (zp : ∀ t,0<z t)
    (μp : ∀ t,0<μ t) (κp : ∀ t,0<κ t) (up : ∀ t,0<u t) (rp : ∀ t,0<r t)
    (αp : ∀ t i,0<α t i) (βp : ∀ t i,0<β t i) (Θp : ∀ t i,0<Θ t i)
    (α1 : ∀ t,finSum (α t)=1) (β1 : ∀ t,finSum (β t)=1) (Θ1 : ∀ t,finSum (Θ t)+μ t=1)
    (lo : ∀ t i,lam t*α t i≤2*Θ t i) (hi : ∀ t i,Θ t i≤2*(lam t*α t i))
    (Ap : ∀ t i,1≤NA t i) (Bp : ∀ t i,1≤NB t i) (Dp : ∀ t,0≤ND t)
    (LA0 : ∀ t,0≤LA t) (LB0 : ∀ t,0≤LB t)
    (La : ∀ t i,NA t i≤LA t*α t i) (Lb : ∀ t i,NB t i≤LB t*β t i)
    (Sa : RealConverges (fun t=>s t*s t*LA t*finSum (fun i=>α t i*NA t i)) 0)
    (Sb : RealConverges (fun t=>s t*s t*LB t*finSum (fun i=>β t i*NB t i)) 0)
    (sd : RealConverges (fun t=>s t*ND t) 0)
    (sw : RealConverges (fun t=>s t/w t) 0) (su : RealConverges (fun t=>s t/u t) 0)
    (sa : ∀ i,RealConverges (fun t=>s t/(w t*α t i)) 0)
    (sb : ∀ i,RealConverges (fun t=>s t/(u t*β t i)) 0)
    (sz : RealConverges (fun t=>s t/z t) 0)
    (co : 0<cOld) (cn : 0<cNew)
    (old : RealConverges (fun t=>(w t/lam t)*μ t/z t) cOld)
    (new : RealConverges (fun t=>κ t*r t/u t) cNew)
    (gap : RealConverges (fun t=>(w t/lam t)/κ t) 0)
    (sL : RealConverges s 0) (κL : RealConverges κ 0) (uL : RealConverges u 0)
    (capAD : ∀ t i,dot (A t i) (D t)≤K)
    (capAB : ∀ t i j,dot (A t i) (B t j)≤K)
    (capDB : ∀ t i,dot (D t) (B t i)≤K)
    (Done : RealConverges (fun t=>w t*z t*(K-dot (coordinates (A t) (α t)) (D t))) Dold)
    (Dtwo : RealConverges (fun t=>κ t*u t*(K-dot
      (fun j=>coordinates (A t) (Θ t) j+μ t*D t j) (coordinates (B t) (β t)))) Dfine) :
    let Z := fun t=>exteriorSites (A t) (B t) (D t)
    let N := fun t=>exteriorSites (NA t) (NB t) (ND t)
    let U := fun t=>exteriorSites (Θ t) (fun j=>r t*β t j) (μ t)
    (∀ i j,NestedPairCoarseGauges s (fun t=>U t (exteriorSiteA i)) (fun t=>U t (exteriorSiteA j))
      (fun t=>N t (exteriorSiteA i)) (fun t=>N t (exteriorSiteA j))) ∧
    (∀ i j,NestedPairCoarseGauges s (fun t=>U t (exteriorSiteB i)) (fun t=>U t (exteriorSiteB j))
      (fun t=>N t (exteriorSiteB i)) (fun t=>N t (exteriorSiteB j))) ∧
    (∀ i j,exteriorGroups i≠exteriorGroups j→NestedDirectedSharpGauges s
      (fun t=>U t i) (fun t=>U t j) (fun t=>K-dot (Z t i) (Z t j))) ∧
    (∀ i,NestedFreeAtomRoom s (fun t=>1+r t) (fun t=>U t i) (fun t=>N t i)) := by
  intro Z N U
  have ⟨fineA,fineD,fineLam,Lam⟩ := nested_refined_physical_rooms s w lam z μ κ α Θ cOld 0
    sp wp lp zp μp κp αp Θp lo sw sa sz co old gap κL
  have AD := nested_physical_old_cross_singleton_packets A D α Θ s w lam z μ K Dold cOld
    αp α1 wp lp zp μp co lo hi capAD Done old sa sz
  let As : Nat→Fin 3→Fin d→R := fun t=>Fin.cases (D t) (A t)
  let Wt : Nat→Fin 3→R := fun t=>Fin.cases (μ t) (Θ t)
  have Wp t i : 0<Wt t i := Fin.cases (μp t) (Θp t) i
  have W1 t : finSum (Wt t)=1 := by
    dsimp [Wt];rw [AwgnFieldProjection.finSum_succ]
    change μ t+finSum (Θ t)=1
    have G:=Θ1 t
    grind only
  have id t : coordinates (As t) (Wt t)=(fun j=>coordinates (A t) (Θ t) j+μ t*D t j) := by
    funext j
    rw [coordinates,AwgnFieldProjection.finSum_succ]
    change μ t*D t j+coordinates (A t) (Θ t) j=_
    grind only
  have CB t (i : Fin 3) j : dot (As t i) (B t j)≤K := Fin.cases (capDB t j) (fun i=>capAB t i j) i
  have RA (i : Fin 3) : RealConverges (fun t=>s t/(κ t*Wt t i)) 0 :=
    Fin.cases fineD fineA i
  have FB := nested_physical_fine_cross_owner_packets As B Wt β s κ u r K Dfine cNew
    Wp βp W1 β1 κp up rp cn CB (by simpa only [id] using Dtwo) new RA sb
  have freeA := nested_free_left_blend_scale s κ u r lam cNew 0 κp up lp Lam fineLam uL new
  have freeB := nested_free_right_blend_scale s κ u r cNew 0 κp up rp cn sL su κL new
  have smallA := nested_profile_coarse_small_from_weighted s LA α NA
    (fun t=>le_of_lt (sp t)) LA0 (fun t i=>le_of_lt (αp t i)) α1 Ap Sa
  have smallB := nested_profile_coarse_small_from_weighted s LB β NB
    (fun t=>le_of_lt (sp t)) LB0 (fun t i=>le_of_lt (βp t i)) β1 Bp Sb
  refine ⟨?_,?_,?_,?_⟩
  · intro i j
    simpa only [U,N,exteriorSites_A] using nested_pair_coarse_gauges_replay s lam LA α Θ NA lp αp LA0
      (fun t i=>AwgnFieldToolkit.le_trans (show (0:R)≤1 by grind only) (Ap t i))
      lo hi La Sa i j
  · intro i j
    simpa only [U,N,exteriorSites_B] using nested_pair_coarse_gauges_replay s r LB β (fun t i=>r t*β t i) NB rp βp LB0
      (fun t i=>AwgnFieldToolkit.le_trans (show (0:R)≤1 by grind only) (Bp t i))
      (fun t i=>by have P := mul_pos (rp t) (βp t i);grind only)
      (fun t i=>by have P := mul_pos (rp t) (βp t i);grind only) Lb Sb i j
  · apply nested_five_sharp_gauges_cases s U Z K
    · intro i j;simpa only [U,Z,exteriorSites_A,exteriorSites_B,As,Wt,Fin.cases_succ] using FB i.succ j
    · intro i;simpa only [U,Z,exteriorSites_A,exteriorSites_D] using AD i
    · intro i
      have L := FB 0 i
      simpa only [U,Z,exteriorSites_B,exteriorSites_D,As,Wt,Fin.cases_zero] using And.intro L.2 L.1
  · refine exterior_sites_cases (fun i=>NestedFreeAtomRoom s (fun t=>1+r t) (fun t=>U t i) (fun t=>N t i)) ?_ ?_ ?_
    · intro i
      simp only [U,N,exteriorSites_A]
      exact ⟨lam,fun t=>α t i,LA,lp,fun t=>αp t i,LA0,fun t=>lo t i,fun t=>La t i,smallA,freeA⟩
    · intro i
      simp only [U,N,exteriorSites_B]
      exact ⟨r,fun t=>β t i,LB,rp,fun t=>βp t i,LB0,
        fun t=>by have P := mul_pos (rp t) (βp t i);grind only,fun t=>Lb t i,smallB,freeB⟩
    · simpa only [U,N,exteriorSites_D] using nested_free_singleton_from_refined_room s κ u r μ ND
        cNew 0 0 sp κp up μp Dp sL sd fineD κL uL new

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
