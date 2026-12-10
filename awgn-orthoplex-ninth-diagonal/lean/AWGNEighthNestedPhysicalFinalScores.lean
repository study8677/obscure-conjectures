import AWGNEighthNestedPhysicalPackets
import AWGNEighthNestedPhysicalFiveBlend
import AWGNEighthPhysicalTwoPairsExteriorDispatch

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_pos mul_nonneg div_mul_cancel)

set_option maxHeartbeats 11500000 in
theorem eighth_nested_physical_final_scores {m n k : Nat}
    (W : Nat→Fin n→Fin (n+4)→R) (W0 : Fin n→Fin (n+4)→R)
    (WI : CoordinateIndependent W0) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+4)→R) (o : Fin n→CentroidBlock m)
    (good : CentroidBlock m→Prop) (s : Nat→R)
    (K H Q S G : R) (K0 : 0≤K) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A B : Fin 2→CentroidBlock m) (D : CentroidBlock m) (F : Fin k→CentroidBlock m)
    (gl : ∀ i,good (exteriorSites A B D i)) (inj : Function.Injective (exteriorSites A B D))
    (fg : ∀ i,good (F i)) (fd : ∀ i j,F i≠exteriorSites A B D j)
    (covers : ∀ i,(∀ j,o i≠exteriorSites A B D j)→∃ j,o i=F j)
    (f : Fin k→Fin (n+4)→R) (fl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (f i j))
    (α β Θ : Nat→Fin 2→R) (w u lam μ κ : Nat→R)
    (v : CentroidBlock m→Fin (n+4)→R) (p q x : Fin (n+4)→R)
    (sp : ∀ t,0<s t) (wp : ∀ t,0<w t) (up : ∀ t,0<u t) (lamp : ∀ t,0<lam t)
    (μp : ∀ t,0<μ t) (κp : ∀ t,0<κ t) (Θp : ∀ t i,0<Θ t i)
    (α1 : ∀ t,finSum (α t)=1) (β1 : ∀ t,finSum (β t)=1) (Θ1 : ∀ t,finSum (Θ t)+μ t=1)
    (lo : ∀ t i,lam t*α t i≤2*Θ t i) (hi : ∀ t i,Θ t i≤2*(lam t*α t i))
    (sL : RealConverges s 0) (uL : RealConverges u 0) (κL : RealConverges κ 0)
    (E : Fin 4→Fin (n+4)→R) (EI : CoordinateIndependent E) (cross : ∀ i j,dot (W0 i) (E j)=0)
    (eA : ∀ j,E 0 j=v (A 0) j/dot (v (A 0)) (v (A 0))) (eD : E 1=v D)
    (eB : ∀ j,E 2 j=v (B 0) j/dot (v (B 0)) (v (B 0))) (eQ : E 3=q)
    (xP : 0<dot x x) (anti : ∃ r:R,0<r ∧ ∀ j,x j= -(r*q j)) :
    let hw := fr.2.2.2.2.2.2.2.1
    let AA := fun t i=>Z t (A i)
    let BB := fun t i=>Z t (B i)
    let DD := fun t=>Z t D
    let z := fun t=>compactSiteWeight (fun _ : Fin 1=>DD t) 0
    let M := fun t j=>coordinates (AA t) (Θ t) j+μ t*DD t j
    let Bm := fun t=>coordinates (BB t) (β t)
    let P := fun t=>orthogonalResidual (W t) (hw t) (M t)
    let Bp := fun t=>orthogonalResidual (W t) (hw t) (Bm t)
    normalizedPhysicalPairPacket W hw AA s α w (v (A 0)) p →
    normalizedPhysicalPairPacket W hw BB s β u (v (B 0)) q →
    EighthPhysicalExteriorRates W hw W0 Z s K A B D α β w u v p q 0 0 →
    (∃ c:R,0<c ∧ RealConverges (fun t=>(w t/lam t)*μ t/z t) c) →
    (∀ j,RealConverges (fun t=>κ t*P t j) (x j)) →
    (∀ j,RealConverges (fun t=>(w t/lam t)*P t j) 0) →
    RelativeScoreTail (fun t=>dot (M t) (Bm t)) (fun t=>dot (P t) (Bp t)) K →
    ∃ J : Nat,∃ θ : Nat→Fin 5→R,
      (∀ t i,0<θ t i) ∧ (∀ t,finSum (θ t)=1) ∧
      (∀ i,RealConverges (fun t=>dot
        (coordinates (fun j=>Z (t+J) (exteriorSites A B D j)) (θ t)) (Z (t+J) (F i))) 0) := by
  intro hw AA BB DD z M Bm P Bp PA PB rates old xL small rel
  obtain ⟨c,cp,oldL⟩ := old
  obtain ⟨J,Θ',β',μ',r,θ,rp,⟨cNew,cNp,cNL⟩,aBox,dBox,bBox,total,defn,θp,mass,bal⟩ :=
    eighth_nested_physical_five_blend W W0 hw WI WL AA BB DD α β Θ s w u lam μ κ z
      (v (A 0)) (v (B 0)) (v D) p q x Θp lamp μp κp wp up (fun _=>compact_weight_positive _ _)
      lo Θ1 β1 E EI cross eA eD eB eQ xP anti PA PB rates.fullD ⟨c,cp,oldL⟩ xL small
  obtain ⟨αp,_,_,sa,_,_,_,_⟩ := PA
  obtain ⟨βp,qL,_,sb,_,_,_,_⟩ := PB
  have roomBase (a : Nat→Fin 2→R) (b : Nat→R) (bp : ∀ t,0<b t)
      (ap : ∀ t i,0<a t i) (a1 : ∀ t,finSum (a t)=1)
      (sa : ∀ i,RealConverges (fun t=>s t/(b t*a t i)) 0) :
      RealConverges (fun t=>s t/b t) 0 := by
    apply nested_room_from_pointwise_comparison s (fun t=>b t*a t 0) b 1
      (fun t=>le_of_lt (sp t)) (fun t=>mul_pos (bp t) (ap t 0)) bp (by grind only) ?_ (sa 0)
    intro t
    have A := nonnegative_finSum_term_le (a t) (fun i=>le_of_lt (ap t i)) 0
    rw [a1 t] at A
    have T := AwgnFieldToolkit.mul_le_mul_of_nonneg_left A (le_of_lt (bp t))
    grind only
  have gp t := (dual_positive_quantities_nonzero _ _ (wp t) (lamp t)).2.2.2
  have gap := nested_compact_gauge_gap (fun t=>w t/lam t) κ P x
    (fun t=>le_of_lt (gp t)) κp small xL xP
  have Dtwo := nested_fine_macro_deficit_limit M Bm P Bp κ u K x q
    (fun t=>le_of_lt (κp t)) (fun t=>le_of_lt (up t)) κL uL xL (by
      intro j
      have F t : coordinates (fun i=>orthogonalResidual (W t) (hw t) (BB t i)) (β t)=Bp t :=
        (weighted_projection_residual_commute _ _ _ _).symm
      simpa only [F] using qL j) rel
  let Pn := fun t D=>centroidRawProfile (Z t D)
  have dg : good D := by simpa only [exteriorSites_D] using gl exteriorSiteD
  have Dsh := fr.1 D dg
  have zRoom : RealConverges (fun t=>s t/z t) 0 := by
    have eq t : s t/z t=s t*Pn t D := by
      have M := compact_weight_profile_mass (fun _ : Fin 1=>DD t) 0
      change z t*Pn t D=1 at M
      have H := compact_weight_positive (fun _ : Fin 1=>DD t) 0
      change 0<z t at H
      have J := div_mul_cancel (a:=s t) (show z t≠0 by grind only)
      have I := div_mul_cancel (a:=1) (show z t≠0 by grind only)
      grind only
    simpa only [eq] using Dsh
  obtain ⟨LA,LA0,La,Sa⟩ := rates.shrinkA
  obtain ⟨LB,LB0,Lb,Sb⟩ := rates.shrinkB
  let Sh := fun (f : Nat→R) (c : R) (P : RealConverges f c)=>convergence_after_common_tail f c P J
  have CAP (t : Nat) (i j : Fin 5) (ne : i≠j) :
      dot (Z t (exteriorSites A B D i)) (Z t (exteriorSites A B D j))≤K :=
    fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (gl i) (gl j) (fun E=>ne (inj E))
  have capAD t i : dot (AA t i) (DD t)≤K := by
    simpa only [AA,DD,exteriorSites_A,exteriorSites_D] using
      CAP t (exteriorSiteA i) exteriorSiteD (by
        intro E
        have P:=congrArg exteriorGroups E
        simp only [exteriorGroups,exteriorSites_A,exteriorSites_D] at P
        exact (by decide : (0:Fin 3)≠2) P)
  have capAB t i j : dot (AA t i) (BB t j)≤K := by
    simpa only [AA,BB,exteriorSites_A,exteriorSites_B] using
      CAP t (exteriorSiteA i) (exteriorSiteB j) (by
        intro E
        have P:=congrArg exteriorGroups E
        simp only [exteriorGroups,exteriorSites_A,exteriorSites_B] at P
        exact (by decide : (0:Fin 3)≠1) P)
  have capDB t i : dot (DD t) (BB t i)≤K := by
    simpa only [DD,BB,exteriorSites_D,exteriorSites_B] using
      CAP t exteriorSiteD (exteriorSiteB i) (by
        intro E
        have P:=congrArg exteriorGroups E
        simp only [exteriorGroups,exteriorSites_D,exteriorSites_B] at P
        exact (by decide : (2:Fin 3)≠1) P)
  have norm1 (t : Nat) (D : CentroidBlock m) : 1≤Pn t D :=
    site_profile_ge_one (fun _ : Fin 1=>Z t D) 0
  have hwData := eighth_nested_physical_packets
    (fun t=>AA (t+J)) (fun t=>BB (t+J)) (fun t=>DD (t+J))
    (fun t i=>Pn (t+J) (A i)) (fun t i=>Pn (t+J) (B i)) (fun t=>Pn (t+J) D)
    (fun t=>LA (t+J)) (fun t=>LB (t+J)) (fun t=>α (t+J)) (fun t=>β (t+J)) (fun t=>Θ (t+J))
    (fun t=>s (t+J)) (fun t=>w (t+J)) (fun t=>lam (t+J)) (fun t=>z (t+J)) (fun t=>μ (t+J))
    (fun t=>κ (t+J)) (fun t=>u (t+J)) r K (-(dot p (v D))) (-(dot x q)) c cNew
    (fun t=>sp _) (fun t=>wp _) (fun t=>lamp _) (fun _=>compact_weight_positive _ _)
    (fun t=>μp _) (fun t=>κp _) (fun t=>up _) rp (fun t=>αp _) (fun t=>βp _) (fun t=>Θp _)
    (fun t=>α1 _) (fun t=>β1 _) (fun t=>Θ1 _) (fun t=>lo _) (fun t=>hi _)
    (fun t i=>norm1 _ _) (fun t i=>norm1 _ _) (fun _=>centroid_raw_profile_nonneg _)
    (fun t=>LA0 _) (fun t=>LB0 _) (fun t=>La _) (fun t=>Lb _) (Sh _ _ Sa) (Sh _ _ Sb) (Sh _ _ Dsh)
    (Sh _ _ (roomBase α w wp αp α1 sa)) (Sh _ _ (roomBase β u up βp β1 sb))
    (fun i=>Sh _ _ (sa i)) (fun i=>Sh _ _ (sb i)) (Sh _ _ zRoom) cp cNp (Sh _ _ oldL) cNL
    (Sh _ _ gap) (Sh _ _ sL) (Sh _ _ κL) (Sh _ _ uL) (fun t=>capAD _) (fun t=>capAB _) (fun t=>capDB _)
    (Sh _ _ rates.cross.2.1) (Sh _ _ Dtwo)
  have Wgt := nested_final_five_reference_bounds (fun t=>Θ (t+J)) (fun t=>β (t+J))
    Θ' β' (fun t=>μ (t+J)) μ' r θ (fun t=>Θp _) (fun t=>βp _) (fun t=>μp _) rp
    (fun t i=>(aBox t i).2) (fun t=>(dBox t).2) (fun t i=>(bBox t i).2) total defn
  let U := fun t=>exteriorSites (Θ (t+J)) (fun j=>r t*β (t+J) j) (μ (t+J))
  have ZE (t : Nat) (i : Fin 5) :
      exteriorSites (AA (t+J)) (BB (t+J)) (DD (t+J)) i=Z (t+J) (exteriorSites A B D i) := by
    refine exterior_sites_cases (fun i=>exteriorSites (AA (t+J)) (BB (t+J)) (DD (t+J)) i=Z (t+J) (exteriorSites A B D i))
      (fun i=>?_) (fun i=>?_) ?_ i <;> simp only [AA,BB,DD,exteriorSites_A,exteriorSites_B,exteriorSites_D]
  have NE (t : Nat) (i : Fin 5) :
      exteriorSites (fun j=>Pn (t+J) (A j)) (fun j=>Pn (t+J) (B j)) (Pn (t+J) D) i=
        Pn (t+J) (exteriorSites A B D i) := by
    refine exterior_sites_cases (fun i=>exteriorSites (fun j=>Pn (t+J) (A j)) (fun j=>Pn (t+J) (B j)) (Pn (t+J) D) i=
      Pn (t+J) (exteriorSites A B D i)) (fun i=>?_) (fun i=>?_) ?_ i <;>
      simp only [exteriorSites_A,exteriorSites_B,exteriorSites_D]
  have E0 t : exteriorSites (AA (t+J)) (BB (t+J)) (DD (t+J))=(fun i=>Z (t+J) (exteriorSites A B D i)) :=
    funext (ZE t)
  have frameJ := physical_mixed_frame_tail_shift Z W o good s K H Q S G J fr
  refine ⟨J,θ,θp,mass,?_⟩
  exact eighth_nested_raw_scores_from_physical_frame (fun t=>W (t+J)) W0 (fun i j=>Sh _ _ (WL i j))
    (fun t=>Z (t+J)) o good (exteriorSites A B D) gl (fun i j h e=>h (inj e)) F f fg fd covers
    (fun i j=>Sh _ _ (fl i j)) (fun t=>s (t+J)) K H Q S G frameJ U θ (fun t=>1+r t) K0
    (fun t=>sp _) (fun t=>by have P:=rp t;grind only) (Sh _ _ sL)
    (fun t i=>(Wgt t i).1) θp mass (fun t i=>(Wgt t i).2.1) (fun t i=>(Wgt t i).2.2)
    (by simpa only [NE,Pn,U] using hwData.1) (by simpa only [NE,Pn,U] using hwData.2.1)
    (by simpa only [ZE,U] using hwData.2.2.1) (by simpa only [NE,Pn,U] using hwData.2.2.2)
    (fun t=>by have B:=funext (bal t);rwa [E0] at B)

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
