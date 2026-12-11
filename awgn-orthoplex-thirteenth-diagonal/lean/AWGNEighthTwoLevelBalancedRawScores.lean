import AWGNEighthTwoLevelOwnerEntry
import AWGNEighthExteriorParametricRawScores

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (mul_pos le_of_lt)

set_option maxHeartbeats 3400000 in
theorem eighth_two_level_balanced_raw_scores {m n D kN : Nat}
    (W : Nat→Fin n→Fin D→R) (W0 : Fin n→Fin D→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin D→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (Ssrc : Fin 5→CentroidBlock m)
    (sg : ∀ i,good (Ssrc i)) (dist : ∀ i j,i≠j→Ssrc i≠Ssrc j)
    (F : Fin kN→CentroidBlock m) (f : Fin kN→Fin D→R)
    (fg : ∀ i,good (F i)) (fd : ∀ i j,F i≠Ssrc j)
    (coverage : ∀ i,(∀ j,o i≠Ssrc j)→∃ j,o i=F j)
    (fl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (f i j))
    (s : Nat→R) (K H Q C G : R)
    (frame : PhysicalMixedFrameTail Z W o good s K H Q C G)
    (A B : Nat→Fin 2→Fin D→R) (Y : Nat→Fin D→R)
    (coord : ∀ t i,exteriorSites (A t) (B t) (Y t) i=Z t (Ssrc i))
    (α β Θ Γ Θ' Γ' : Nat→Fin 2→R) (w u k d ξ lam mu nu LA LB : Nat→R)
    (sp : ∀ t,0<s t) (sL : RealConverges s 0) (K0 : 0≤K)
    (ap : ∀ t i,0<α t i) (bp : ∀ t i,0<β t i) (tp : ∀ t i,0<Θ t i) (gp : ∀ t i,0<Γ t i)
    (ta : ∀ t i,0<Θ' t i ∧ Θ t i≤2*Θ' t i ∧ Θ' t i≤2*Θ t i)
    (tb : ∀ t i,0<Γ' t i ∧ Γ t i≤2*Γ' t i ∧ Γ' t i≤2*Γ t i)
    (am : ∀ t,finSum (α t)=1) (bm : ∀ t,finSum (β t)=1)
    (mass : ∀ t,finSum (Θ t)+finSum (Γ t)=1)
    (wp : ∀ t,0<w t) (up : ∀ t,0<u t) (kp : ∀ t,0<k t) (dp : ∀ t,0<d t)
    (lp : ∀ t,0<lam t) (mp : ∀ t,0<mu t) (ξp : ∀ t,0<ξ t) (np : ∀ t,0<nu t)
    (boxA : ∀ t i,lam t*α t i≤2*Θ t i ∧ Θ t i≤2*(lam t*α t i))
    (boxB : ∀ t i,mu t*β t i≤2*Γ t i ∧ Γ t i≤2*(mu t*β t i))
    (LA0 : ∀ t,0≤LA t) (LB0 : ∀ t,0≤LB t)
    (NA : ∀ t i,centroidRawProfile (A t i)≤LA t*α t i)
    (NB : ∀ t i,centroidRawProfile (B t i)≤LB t*β t i)
    (lab : RealConverges (fun t=>s t*s t*LA t*finSum (fun i=>α t i*centroidRawProfile (A t i))) 0)
    (lbb : RealConverges (fun t=>s t*s t*LB t*finSum (fun i=>β t i*centroidRawProfile (B t i))) 0)
    (rwA : ∀ i,RealConverges (fun t=>s t/(w t*α t i)) 0)
    (ruB : ∀ i,RealConverges (fun t=>s t/(u t*β t i)) 0)
    (rkA : ∀ i,RealConverges (fun t=>s t/(k t*Θ t i)) 0)
    (rkB : ∀ i,RealConverges (fun t=>s t/(k t*Γ t i)) 0)
    (rd : RealConverges (fun t=>s t/d t) 0)
    (mA : RealConverges (fun t=>w t/(ξ t*lam t)) 0)
    (mB : RealConverges (fun t=>u t/(ξ t*mu t)) 0)
    (mD : RealConverges (fun t=>d t/nu t) 0)
    (c e gAB gMD : R) (cp : 0<c) (ep : 0<e)
    (rAB : RealConverges (fun t=>w t*(mu t/lam t)/u t) c)
    (rMD : RealConverges (fun t=>k t*(nu t/ξ t)/d t) e) :
    let U := fun t=>coordinates (A t) (α t)
    let V := fun t=>coordinates (B t) (β t)
    let M := fun t j=>coordinates (A t) (Θ t) j+coordinates (B t) (Γ t) j
    let θ := fun t=>exteriorSites (fun i=>ξ t*Θ' t i) (fun i=>ξ t*Γ' t i) (nu t)
    let N := fun t=>coordinates (fun i=>Z t (Ssrc i)) (θ t)
    let hW := frame.2.2.2.2.2.2.2.1
    RealConverges (fun t=>w t*u t*(K-dot (U t) (V t))) gAB →
    RealConverges (fun t=>k t*d t*(K-dot (M t) (Y t))) gMD →
    (∀ t,finSum (θ t)=1) →
    (∀ t,orthogonalResidual (W t) (hW t) (N t)=(fun _=>0)) →
    ∀ i,RealConverges (fun t=>dot (N t) (Z t (F i))) 0 := by
  intro U V M θ N hW gapAB gapMD θm balanced
  have cap t i j (ne : exteriorGroups i≠exteriorGroups j) :
      dot (exteriorSites (A t) (B t) (Y t) i) (exteriorSites (A t) (B t) (Y t) j)≤K := by
    rw [coord,coord]
    exact frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (sg i) (sg j) (dist i j (fun h=>ne (congrArg exteriorGroups h)))
  have witness := eighth_two_level_cross_witness A B Y α β Θ Γ s w u k d ξ lam mu nu K K0 ap bp tp gp am bm mass
    wp up kp dp lp mp ξp np boxA boxB rwA ruB rkA rkB rd c e gAB gMD cp ep rAB rMD cap gapAB gapMD
  have wa : RealConverges (fun t=>s t/w t) 0 :=
    normal_owner_rate_above_convex_atom s w (fun t=>α t 0) wp (fun t=>ap t 0) (fun t=>by
      have H:=nonnegative_finSum_term_le (α t) (fun j=>le_of_lt (ap t j)) 0
      rwa [am] at H) (rwA 0)
  have wb : RealConverges (fun t=>s t/u t) 0 :=
    normal_owner_rate_above_convex_atom s u (fun t=>β t 0) up (fun t=>bp t 0) (fun t=>by
      have H:=nonnegative_finSum_term_le (β t) (fun j=>le_of_lt (bp t j)) 0
      rwa [bm] at H) (ruB 0)
  have yEq t : Y t=Z t (Ssrc exteriorSiteD) := by
    simpa only [exteriorSites_D] using coord t exteriorSiteD
  have shrD : RealConverges (fun t=>s t*centroidRawProfile (Y t)) 0 := by
    simpa only [yEq] using frame.1 _ (sg exteriorSiteD)
  have θp t : ∀ i,0<θ t i := exterior_sites_cases _
    (fun i=>by simpa only [θ,exteriorSites_A] using mul_pos (ξp t) (ta t i).1)
    (fun i=>by simpa only [θ,exteriorSites_B] using mul_pos (ξp t) (tb t i).1)
    (by simpa only [θ,exteriorSites_D] using np t)
  obtain ⟨entry,toFree⟩ := eighth_two_level_owner_entry_limits A B Y α β Θ Γ Θ' Γ' s w u d ξ lam mu nu LA LB K
    sp sL ap bp tp gp ta tb am bm wp up dp lp mp ξp np boxA boxB LA0 LB0 NA NB lab lbb shrD wa wb rd mA mB mD witness
  exact eighth_exterior_parametric_raw_scores W W0 WL Z o good Ssrc sg dist F f fg fd coverage fl
    s K H Q C G frame sp sL θ θp θm (by simpa only [coord] using entry)
    (by simpa only [coord] using toFree) balanced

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
