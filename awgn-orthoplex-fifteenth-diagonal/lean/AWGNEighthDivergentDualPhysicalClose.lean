import AWGNDivergentDualSecondNormalBalance
import AWGNDivergentDualEffectiveRate
import AWGNSecondDualCorrectionRoom
import AWGNSecondDualNormalization
import AWGNEighthTwoLevelBalancedRawScores
import AWGNEighthDivergentMergeOpposition
import AWGNPhysicalFourInteriorResult

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (mul_pos le_of_lt div_mul_cancel)

set_option maxHeartbeats 7700000 in
theorem eighth_divergent_dual_physical_close {m n kN : Nat}
    (W : Nat→Fin n→Fin (n+4)→R) (W0 : Fin n→Fin (n+4)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+4)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A B : Fin 2→CentroidBlock m) (D : CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i)) (dg : good D)
    (inj : ∀ i j,exteriorSites A B D i=exteriorSites A B D j→i=j)
    (F : Fin kN→CentroidBlock m) (f : Fin kN→Fin (n+4)→R)
    (fg : ∀ i,good (F i)) (fd : ∀ i j,F i≠exteriorSites A B D j)
    (coverage : ∀ i,(∀ j,o i≠exteriorSites A B D j)→∃ j,o i=F j)
    (fl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (f i j))
    (s w u k d lam mu : Nat→R) (K H Q C G : R) (K0 : 0≤K)
    (frame : PhysicalMixedFrameTail Z W o good s K H Q C G)
    (α β Θ Γ : Nat→Fin 2→R) (sp : ∀ t,0<s t) (sL : RealConverges s 0)
    (am : ∀ t,finSum (α t)=1) (bm : ∀ t,finSum (β t)=1)
    (wp : ∀ t,0<w t) (up : ∀ t,0<u t) (kp : ∀ t,0<k t) (dp : ∀ t,0<d t)
    (wl : RealConverges w 0) (ul : RealConverges u 0) (kl : RealConverges k 0) (dl : RealConverges d 0)
    (mix : ∀ t,0<lam t ∧ 0<mu t ∧ lam t+mu t=1)
    (asum : ∀ t,finSum (Θ t)=lam t) (bsum : ∀ t,finSum (Γ t)=mu t)
    (boxA : ∀ t i,0<Θ t i ∧ lam t*α t i≤2*Θ t i ∧ Θ t i≤2*(lam t*α t i))
    (boxB : ∀ t i,0<Γ t i ∧ mu t*β t i≤2*Γ t i ∧ Γ t i≤2*(mu t*β t i))
    (v : CentroidBlock m→Fin (n+4)→R) (p q x : Fin (n+4)→R)
    (wi : CoordinateIndependent W0)
    (wnA : ∀ i,dot (W0 i) (v (A 0))=0) (wnB : ∀ i,dot (W0 i) (v (B 0))=0)
    (wnq : ∀ i,dot (W0 i) q=0) (wnD : ∀ i,dot (W0 i) (v D)=0)
    (aP : 0<dot (v (A 0)) (v (A 0))) (bP : 0<dot (v (B 0)) (v (B 0)))
    (qP : 0<dot q q) (yP : 0<dot (v D) (v D)) (xP : 0<dot x x)
    (ab : dot (v (A 0)) (v (B 0))=0)
    (aq : dot (v (A 0)) q=0) (bq : dot (v (B 0)) q=0)
    (ad : dot (v (A 0)) (v D)=0) (bd : dot (v (B 0)) (v D)=0) (qd : dot q (v D)=0)
    (c e : R) (cp : 0<c) (ep : 0<e)
    (ratio : RealConverges (fun t=>w t*(mu t/lam t)/u t) c)
    (opp : ∀ j,x j= -(e*v D j)) :
    let hw := frame.2.2.2.2.2.2.2.1
    let M := fun t j=>coordinates (fun i=>Z t (A i)) (Θ t) j+coordinates (fun i=>Z t (B i)) (Γ t) j
    let P := fun t=>orthogonalResidual (W t) (hw t) (M t)
    let Y := fun t=>orthogonalResidual (W t) (hw t) (Z t D)
    normalizedPhysicalPairPacket W hw (fun t i=>Z t (A i)) s α w (v (A 0)) p →
    normalizedPhysicalPairPacket W hw (fun t i=>Z t (B i)) s β u (v (B 0)) q →
    EighthPhysicalExteriorRates W hw W0 Z s K A B D α β w u v p q 0 0 →
    (∀ j,RealConverges (fun t=>(w t/lam t)*P t j) 0) →
    (∀ j,RealConverges (fun t=>k t*P t j) (x j)) →
    (∀ j,RealConverges (fun t=>d t*Y t j) (v D j)) →
    RealConverges (fun t=>s t/d t) 0 →
    RelativeScoreTail (fun t=>dot (M t) (Z t D)) (fun t=>dot (P t) (Y t)) K →
    ∃ J : Nat,∃ θ : Nat→Fin 5→R,(∀ t i,0<θ t i) ∧ (∀ t,finSum (θ t)=1) ∧
      ∀ i,RealConverges (fun t=>dot (coordinates (fun j=>Z (t+J) (exteriorSites A B D j)) (θ t))
        (Z (t+J) (F i))) 0 := by
  intro hw M P Y PA PB rates gauge kL dL ds UY
  have wp' := divergent_dual_effective_rate_room P x w u lam mu k c wp up
    (fun t=>(mix t).1) (fun t=>(mix t).2.1) kp cp xP ratio gauge kL
  obtain ⟨aP0,aM,aInv,aRoom,a,aPos,aL,aB⟩ := PA
  obtain ⟨bP0,bM,bInv,bRoom,b,bPos,bL,bB⟩ := PB
  let A0 := fun t i=>orthogonalResidual (W t) (hw t) (Z t (A i))
  let B0 := fun t i=>orthogonalResidual (W t) (hw t) (Z t (B i))
  let eA := fun j=>v (A 0) j/dot (v (A 0)) (v (A 0))
  let eB := fun j=>v (B 0) j/dot (v (B 0)) (v (B 0))
  let E : Fin 4→Fin (n+4)→R := Fin.cases eA (Fin.cases eB (Fin.cases q (fun _ : Fin 1=>v D)))
  have AS : eA=(fun j=>(1/dot (v (A 0)) (v (A 0)))*v (A 0) j) := by funext j;dsimp [eA];grind only
  have BS : eB=(fun j=>(1/dot (v (B 0)) (v (B 0)))*v (B 0) j) := by funext j;dsimp [eB];grind only
  have eAp : 0<dot eA eA := by
    rw [AS,dot_scale_left_real,dot_scale_right_real]
    exact mul_pos (inverse_positive_of_positive _ aP) (mul_pos (inverse_positive_of_positive _ aP) aP)
  have eBp : 0<dot eB eB := by
    rw [BS,dot_scale_left_real,dot_scale_right_real]
    exact mul_pos (inverse_positive_of_positive _ bP) (mul_pos (inverse_positive_of_positive _ bP) bP)
  have eAB : dot eA eB=0 := by rw [AS,BS,dot_scale_left_real,dot_scale_right_real,ab];grind only
  have eAQ : dot eA q=0 := by rw [AS,dot_scale_left_real,aq];grind only
  have eBQ : dot eB q=0 := by rw [BS,dot_scale_left_real,bq];grind only
  have eAD : dot eA (v D)=0 := by rw [AS,dot_scale_left_real,ad];grind only
  have eBD : dot eB (v D)=0 := by rw [BS,dot_scale_left_real,bd];grind only
  have eW i (j : Fin 4) : dot (W0 i) (E j)=0 := by
    refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun j=>Fin.cases (wnq i) (fun _=>wnD i) j) j) j
    · change dot (W0 i) eA=0;rw [AS,dot_scale_right_real,wnA];grind only
    · change dot (W0 i) eB=0;rw [BS,dot_scale_right_real,wnB];grind only
  have eI : CoordinateIndependent E := by
    apply AwgnFieldProjection.orthogonal_independent
    · intro i
      have pos : 0<dot (E i) (E i) :=
        Fin.cases eAp (fun j=>Fin.cases eBp (fun j=>Fin.cases qP (fun _=>yP) j) j) i
      grind only
    · intro i j
      refine Fin.cases ?_ (fun i=>Fin.cases ?_ (fun i=>Fin.cases ?_ (fun i=>?_) i) i) i
      · refine Fin.cases (fun N=>False.elim (N rfl)) (fun j=>Fin.cases (fun _=>eAB)
          (fun j=>Fin.cases (fun _=>eAQ) (fun _ _=>eAD) j) j) j
      · refine Fin.cases (fun _=>(dot_comm _ _).trans eAB)
          (fun j=>Fin.cases (fun N=>False.elim (N rfl)) (fun j=>Fin.cases (fun _=>eBQ) (fun _ _=>eBD) j) j) j
      · refine Fin.cases (fun _=>(dot_comm _ _).trans eAQ)
          (fun j=>Fin.cases (fun _=>(dot_comm _ _).trans eBQ)
          (fun j=>Fin.cases (fun N=>False.elim (N rfl)) (fun _ _=>qd) j) j) j
      · refine Fin.cases (fun _=>(dot_comm _ _).trans eAD)
          (fun j=>Fin.cases (fun _=>(dot_comm _ _).trans eBD) (fun j=>Fin.cases (fun _=>(dot_comm _ _).trans qd)
          (fun j N=>False.elim (N (congrArg (fun z : Fin 1=>z.succ.succ.succ) (Subsingleton.elim i j)))) j) j) j
  have aRoom' i := second_dual_room_via_effective_rate a w k lam (fun t=>α t i) (fun t=>Θ t i)
    (fun t=>le_of_lt (aPos t)) wp kp (fun t=>(mix t).1) (fun t=>aP0 t i) (fun t=>(boxA t i).1)
    (fun t=>(boxA t i).2.1) wp'.1 ⟨2,by grind only,by
      obtain ⟨J,H⟩ := aB i
      exact ⟨J,fun t ht=>(H t ht).2⟩⟩
  have bRoom' i := second_dual_room_via_effective_rate b u k mu (fun t=>β t i) (fun t=>Γ t i)
    (fun t=>le_of_lt (bPos t)) up kp (fun t=>(mix t).2.1) (fun t=>bP0 t i) (fun t=>(boxB t i).1)
    (fun t=>(boxB t i).2.1) wp'.2 ⟨2,by grind only,by
      obtain ⟨J,H⟩ := bB i
      exact ⟨J,fun t ht=>(H t ht).2⟩⟩
  have sBound (z : Nat→R) (L : RealConverges z 0) : ∃ C:R,0≤C ∧ ∃ J : Nat,∀ t,J≤t→z t≤C := by
    obtain ⟨J,H⟩ := L 1 (by grind only)
    exact ⟨1,by grind only,J,fun t ht=>by have E := (H t ht).1;grind only⟩
  have skA i := second_dual_room_via_effective_rate s w k lam (fun t=>α t i) (fun t=>Θ t i)
    (fun t=>le_of_lt (sp t)) wp kp (fun t=>(mix t).1) (fun t=>aP0 t i) (fun t=>(boxA t i).1)
    (fun t=>(boxA t i).2.1) wp'.1 (sBound _ (aRoom i))
  have skB i := second_dual_room_via_effective_rate s u k mu (fun t=>β t i) (fun t=>Γ t i)
    (fun t=>le_of_lt (sp t)) up kp (fun t=>(mix t).2.1) (fun t=>bP0 t i) (fun t=>(boxB t i).1)
    (fun t=>(boxB t i).2.1) wp'.2 (sBound _ (bRoom i))
  have third i : RealConverges (fun t=>(u t/k t)*β t i/Γ t i) 0 := by
    have L := second_dual_room_via_effective_rate (fun t=>u t*β t i) u k mu (fun t=>β t i) (fun t=>Γ t i)
      (fun t=>le_of_lt (mul_pos (up t) (bP0 t i))) up kp (fun t=>(mix t).2.1) (fun t=>bP0 t i)
      (fun t=>(boxB t i).1) (fun t=>(boxB t i).2.1) wp'.2 ⟨1,by grind only,0,fun t _=>by
        have U := div_mul_cancel (a:=1) (show u t*β t i≠0 by have H:=mul_pos (up t) (bP0 t i);grind only)
        grind only⟩
    have E : (fun t=>(u t/k t)*β t i/Γ t i)=(fun t=>(u t*β t i)/(k t*Γ t i)) := by
      funext t
      have a := div_mul_cancel (a:=u t) (show k t≠0 by have H:=kp t;grind only)
      have b := div_mul_cancel (a:=(u t/k t)*β t i) (show Γ t i≠0 by have H:=(boxB t i).1;grind only)
      have qn : k t*Γ t i≠0 := by have H:=mul_pos (kp t) (boxB t i).1;grind only
      have c := div_mul_cancel (a:=u t*β t i) qn
      have d := div_mul_cancel (a:=1) qn
      have E : ((u t/k t)*β t i/Γ t i)*(k t*Γ t i)=(u t*β t i)/(k t*Γ t i)*(k t*Γ t i) := by grind only
      have Q := congrArg (fun r:R=>r*(1/(k t*Γ t i))) E
      grind only
    rwa [E]
  have pr t : P t=(fun j=>coordinates (A0 t) (Θ t) j+coordinates (B0 t) (Γ t) j) := by
    unfold P M
    rw [orthogonal_residual_add_vectors,weighted_projection_residual_commute,weighted_projection_residual_commute]
  have assocDiv (a b c : R) (bp : 0<b) (cp : 0<c) : a/b/c=a/(b*c) := by
    have A := div_mul_cancel (a:=a) (show b≠0 by grind only)
    have B := div_mul_cancel (a:=a/b) (show c≠0 by grind only)
    have C := div_mul_cancel (a:=a) (show b*c≠0 by grind only)
    have D := div_mul_cancel (a:=1) (show b*c≠0 by grind only)
    have EQ : (a/b/c)*(b*c)=(a/(b*c))*(b*c) := by grind only
    have H := congrArg (fun r:R=>r*(1/(b*c))) EQ
    grind only
  obtain ⟨J,Θ',Γ',ν,νp,νL,ta,tb,bal,aSum,ε,εL,bSum⟩ :=
    divergent_dual_second_normal_balance W W0 A0 B0 Y Θ Γ β a b u d k eA eB q (v D) x e
      wi eI eW WL (fun t i j=>orthogonal_residual_spec _ _ _ i) (fun t i j=>orthogonal_residual_spec _ _ _ i)
      (fun t i=>orthogonal_residual_spec _ _ _ i) aL bL bM dL ep opp kp dp
      (fun t i=>(boxA t i).1) (fun t i=>(boxB t i).1) (fun i=>by rw [show (fun t=>a t/k t/Θ t i)=(fun t=>a t/(k t*Θ t i)) from funext (fun t=>assocDiv _ _ _ (kp t) (boxA t i).1)];exact aRoom' i)
      (fun i=>by rw [show (fun t=>b t/k t/Γ t i)=(fun t=>b t/(k t*Γ t i)) from funext (fun t=>assocDiv _ _ _ (kp t) (boxB t i).1)];exact bRoom' i) third
      (fun j=>by simpa only [pr] using kL j)
  let sh (g : Nat→R) (a : R) (h : RealConverges g a) := convergence_after_common_tail g a h J
  have normRates := second_dual_normalization_rates Θ' Γ' ν (fun t=>lam (t+J)) (fun t=>mu (t+J))
    (fun t=>w (t+J)) (fun t=>u (t+J)) (fun t=>d (t+J)) (fun t=>k (t+J)) ε e c
    (fun t i=>(tb t i).1) νp (fun t=>(mix (t+J)).1) (fun t=>(mix (t+J)).2.1)
    (fun t=>wp _) (fun t=>up _) (fun t=>dp _) (fun t=>kp _) ep (fun t=>(mix (t+J)).2.2)
    (fun t=>by rw [aSum,asum]) (fun t=>by rw [bSum,bsum,bm,Lean.Grind.Semiring.mul_one])
    (sh _ _ ratio) (sh _ _ kl) (sh _ _ ul) (sh _ _ dl) εL νL (sh _ _ wp'.1) (sh _ _ wp'.2)
  let ξ := fun t=>(1:R)/(finSum (Θ' t)+finSum (Γ' t)+ν t)
  let ν' := fun t=>ξ t*ν t
  obtain ⟨ξp,θm,mA,mB,mD,rD,_⟩ := normRates
  let θ := fun t=>exteriorSites (fun i=>ξ t*Θ' t i) (fun i=>ξ t*Γ' t i) (ν' t)
  let A' := fun t i=>Z (t+J) (A i)
  let B' := fun t i=>Z (t+J) (B i)
  let D' := fun t=>Z (t+J) D
  have coord t i : exteriorSites (A' t) (B' t) (D' t) i=Z (t+J) (exteriorSites A B D i) := by
    refine exterior_sites_cases (fun i=>exteriorSites (A' t) (B' t) (D' t) i=Z (t+J) (exteriorSites A B D i))
      (fun i=>?_) (fun i=>?_) ?_ i <;> simp only [A',B',D',exteriorSites_A,exteriorSites_B,exteriorSites_D]
  have hbal t : orthogonalResidual (W (t+J)) (hw (t+J))
      (coordinates (fun i=>Z (t+J) (exteriorSites A B D i)) (θ t))=(fun _=>0) := by
    rw [show (fun i=>Z (t+J) (exteriorSites A B D i))=exteriorSites (A' t) (B' t) (D' t) from funext (fun i=>(coord t i).symm)]
    unfold θ
    rw [exterior_sites_coordinates,orthogonal_residual_add_vectors,orthogonal_residual_add_vectors,
      weighted_projection_residual_commute,weighted_projection_residual_commute,fixed_frame_residual_scale]
    funext j
    have scale (X : Fin 2→Fin (n+4)→R) (a : Fin 2→R) :
        coordinates X (fun i=>ξ t*a i) j=ξ t*coordinates X a j := by
      unfold coordinates
      rw [←AwgnFieldProjection.finSum_scale]
      congr 1
      funext i
      grind only
    change coordinates (A0 (t+J)) (fun i=>ξ t*Θ' t i) j+coordinates (B0 (t+J)) (fun i=>ξ t*Γ' t i) j+
      ν' t*Y (t+J) j=0
    rw [scale,scale]
    have EE := congrArg (fun z:R=>ξ t*z) (bal t j)
    dsimp only [ν']
    grind only
  have gAB := rates.cross.1 (by simpa only [AwgnFieldToolkit.zero_mul] using limit_mul _ _ _ _ wl ul)
  have gMD := compact_relative_deficit_general M (fun t=>Z t D) P Y k d K x (v D)
    (fun t=>le_of_lt (kp t)) (fun t=>le_of_lt (dp t))
    (by simpa only [AwgnFieldToolkit.zero_mul] using limit_mul _ _ _ _ kl dl) kL dL UY
  obtain ⟨LA,LA0,NA,lab⟩ := rates.shrinkA
  obtain ⟨LB,LB0,NB,lbb⟩ := rates.shrinkB
  let sf := physical_mixed_frame_tail_shift Z W o good s K H Q C G J frame
  have sg : ∀ i,good (exteriorSites A B D i) := by
    refine exterior_sites_cases _ (fun i=>?_) (fun i=>?_) ?_
    · simpa only [exteriorSites_A] using ag i
    · simpa only [exteriorSites_B] using bg i
    · simpa only [exteriorSites_D] using dg
  have dist i j (ne : i≠j) : exteriorSites A B D i≠exteriorSites A B D j := fun H=>ne (inj i j H)
  refine ⟨J,θ,?_,θm,?_⟩
  · intro t
    refine exterior_sites_cases (fun i=>0<θ t i) (fun i=>?_) (fun i=>?_) ?_
    · simpa only [θ,exteriorSites_A] using mul_pos (ξp t) (ta t i).1
    · simpa only [θ,exteriorSites_B] using mul_pos (ξp t) (tb t i).1
    · simpa only [θ,exteriorSites_D] using mul_pos (ξp t) (νp t)
  exact eighth_two_level_balanced_raw_scores (fun t=>W (t+J)) W0 (fun i j=>sh _ _ (WL i j))
    (fun t=>Z (t+J)) o good (exteriorSites A B D) sg dist F f fg fd coverage (fun i j=>sh _ _ (fl i j))
    (fun t=>s (t+J)) K H Q C G sf A' B' D' coord
    (fun t=>α (t+J)) (fun t=>β (t+J)) (fun t=>Θ (t+J)) (fun t=>Γ (t+J)) Θ' Γ'
    (fun t=>w (t+J)) (fun t=>u (t+J)) (fun t=>k (t+J)) (fun t=>d (t+J)) ξ
    (fun t=>lam (t+J)) (fun t=>mu (t+J)) ν' (fun t=>LA (t+J)) (fun t=>LB (t+J))
    (fun t=>sp _) (sh _ _ sL) K0 (fun t=>aP0 _) (fun t=>bP0 _) (fun t i=>(boxA _ i).1)
    (fun t i=>(boxB _ i).1) ta tb (fun t=>am _) (fun t=>bm _)
    (fun t=>by rw [asum,bsum];exact (mix _).2.2)
    (fun t=>wp _) (fun t=>up _) (fun t=>kp _) (fun t=>dp _)
    (fun t=>(mix _).1) (fun t=>(mix _).2.1) ξp (fun t=>mul_pos (ξp t) (νp t))
    (fun t i=>(boxA _ i).2) (fun t i=>(boxB _ i).2)
    (fun t=>LA0 _) (fun t=>LB0 _) (fun t=>NA _) (fun t=>NB _) (sh _ _ lab) (sh _ _ lbb)
    (fun i=>sh _ _ (aRoom i)) (fun i=>sh _ _ (bRoom i))
    (fun i=>sh _ _ (skA i)) (fun i=>sh _ _ (skB i)) (sh _ _ ds) mA mB mD
    c e _ _ cp ep (sh _ _ ratio) rD (sh _ _ gAB) (sh _ _ gMD) θm hbal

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
