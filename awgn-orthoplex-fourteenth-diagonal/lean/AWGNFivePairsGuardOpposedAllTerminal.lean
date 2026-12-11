import AWGNTenthActualFourPairsEnergy
import AWGNFourteenthFivePairSelectors
import AWGNFivePairLinePacketRouting
import AWGNFivePairsPostGuardMixedOpposedTargets
import AWGNFivePairsPostGuardTwoRetainedTargets

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 12000000 in
theorem five_pairs_guard_opposed_all_terminal_seven {m n f : Nat}
    (W : Nat→Fin n→Fin (n+7)→R) (W0 : Fin n→Fin (n+7)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+7)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (K0 : 0≤K) (sp : ∀ t,0<s t)
    (frame : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin 5→Fin 2→CentroidBlock m) (D : CentroidBlock m)
    (ag : ∀ i j,good (A i j)) (ai : ∀ i,Function.Injective (A i))
    (dg : good D) (da : ∀ i j,D≠A i j)
    (dis : ∀ i j,i≠j→∀ a b,A i a≠A j b)
    (v : CentroidBlock m→Fin (n+7)→R) (ω : CentroidBlock m→R)
    (az : ∀ i j,ω (A i j)=0) (dz : ω D=0)
    (pk : ∀ i,PairCoveringCompactOnUniversalResidual W W0 Z o good (A i) s K S v id)
    (cA : Fin 5→R) (cp : ∀ i,0<cA i) (opp_orig : ∀ i j,v (A i 1) j= -(cA i*v (A i 0) j))
    (ep : ∀ i,0<dot (v (A i 0)) (v (A i 0))) (dp : 0<dot (v D) (v D))
    (ED0 : ∀ i,dot (v (A i 0)) (v D)=0)
    (E0 : Fin 5→Fin (n+7)→R) (Eeq : ∀ i,E0 i=v (A i 1))
    (EI : CoordinateIndependent E0) (ED : ∀ i,dot (E0 i) (v D)=0)
    (ao : ∀ i j,i≠j→dot (v (A i 1)) (v (A j 1))=0)
    (l : Fin 5→Fin 2→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>v (A i j)) (l i)=(fun _=>0))
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fi : Function.Injective F)
    (fa : ∀ i j k,F i≠A j k) (df : ∀ i,D≠F i)
    (y : Fin f→Fin (n+7)→R) (yf : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (r : Fin 5) (wz_orig : (pk r).weight=0)
    (c : R) (cpos : 0<c) (vo : ∀ j,(pk r).val j= -(c*v D j))
    (be : ∀ i,i≠r→∀ j,dot (E0 j) (pk i).val=0)
    (bd : ∀ i,i≠r→dot (v D) (pk i).val=0)
    (ye : ∀ i j,dot (E0 j) (y i)=0) (yd : ∀ i,dot (v D) (y i)=0) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ E,good E→RealConverges (fun t=>inv t E) (ω E)) →
    (∀ E,good E→∀ j,RealConverges (fun t=>inv t E*Z t E j) (v E j)) →
    let M := appendReservedOwner (A r) D
    let B := fun (i : Fin 4)=>A (spare_four_of_fiveSevenResidual r i)
    (∃ σ : Nat→Nat,StrictSteps σ ∧ ∃ γ : Nat→Fin 3→R,
      (∀ t j,0≤γ t j) ∧ (∀ t,finSum (γ t)=1) ∧
      HasTargetDotEdges (4+f) (fun t=>Fin.cases
        (coordinates (fun i=>Z (σ t) (M i)) (γ t))
        (Fin.addCases (fun i=>coordinates (fun j=>Z (σ t) (B i j)) ((pk (spare_four_of_fiveSevenResidual r i)).α (σ t)))
          (fun i=>Z (σ t) (F i))))) ∨ Nonempty (StableGroupTargetWitness 4 good Z F) := by
  classical
  intro inv iw iv M B
  let ix := spare_four_of_fiveSevenResidual r
  have ir i : ix i≠r := spare_four_of_five_avoidsSevenResidual r i
  have ii : Function.Injective ix := fun i j e=>spare_four_of_five_injectiveSevenResidual r i j e
  obtain ⟨act,σ,ss,branch⟩ := five_pairs_after_guard_absorption_history_line_routes_seven W W0 WL Z o good s K H Q S G K0 sp frame
    A D ag ai dg da dis v ω az dz pk cA cp opp_orig ep dp ED0 E0 Eeq EI ED l lp lz F fg fi fa df y yf r wz_orig c cpos vo be bd ye yd iw iv
  let τ := fun t=>act.σ (σ t)
  have ts : StrictSteps τ := strict_steps_compose_sequences act.σ σ act.ss ss
  let Lτ := fun (x : Nat→R) (z : R) (h : RealConverges x z)=>limit_along_strict_steps x z h τ ts
  rcases branch with done|⟨head,Ω,x,xmass,ΩL,xL,xG,cross,⟨i,j,ij,iz,jz,⟨b,bp,oppij⟩,later⟩⟩
  · exact Or.inl ⟨τ,ts,(fun t=>act.θ (σ t)),(fun t j=>le_of_lt (act.tp _ _)),(fun t=>act.tm _),done⟩
  let P := fun t=>orthogonalResidual (fun i=>W (τ t) (head.p i)) (head.hp t)
    (coordinates (fun i=>Z (τ t) (M i)) (act.θ (σ t)))
  let g : Fin ((4+f)+1)→R := Fin.cases Ω
    (Fin.addCases (fun i=>(pk (ix i)).weight) (fun _ : Fin f=>(1:R)))
  let V : Fin ((4+f)+1)→Fin (n+7)→R := Fin.cases x (Fin.addCases (fun i=>(pk (ix i)).val) y)
  let slot := fun j : Fin 4=>(Fin.castAdd f j).succ
  have slotI : Function.Injective slot := fun i j e=>Fin.ext (congrArg (fun k : Fin (4+f)=>k.val) (Fin.succ_inj.mp e))
  have sz i : slot i≠0 := Fin.succ_ne_zero _
  have finext (a : Fin f) : (Fin.natAdd 4 a).succ≠i ∧ (Fin.natAdd 4 a).succ≠j := by
    have fact z : (Fin.natAdd 4 a).succ=z→g z=1 := by
      intro e
      rw [←e]
      simp only [g,Fin.cases_succ,Fin.addCases_right]
    exact ⟨fun e=>by have E:=fact _ e;grind only,fun e=>by have E:=fact _ e;grind only⟩
  have fz a z : RealConverges (fun t=>Z (τ t) (F a) z) 0 := by
    have h := (later _ (finext a).1 (finext a).2).2
    have J : y a=(fun _=>0) := by simpa only [V,Fin.cases_succ,Fin.addCases_right] using h
    rw [←congrFun J z]
    exact Lτ _ _ (yf _ _)
  have zeros (u : Fin 4) (nui : slot u≠i) (nuj : slot u≠j) :
      ∀ h,RealConverges (fun t=>orthogonalResidual (fun k=>W (τ t) ((pk (ix u)).p k))
        ((pk (ix u)).h (τ t)) (coordinates (fun k=>Z (τ t) (A (ix u) k)) ((pk (ix u)).α (τ t))) h) 0 := by
    obtain ⟨pg,z⟩ := later _ nui nuj
    have pg : 0<(pk (ix u)).weight := by simpa only [g,slot,Fin.cases_succ,Fin.addCases_left] using pg
    have Z0 : (pk (ix u)).val=(fun _=>0) := by simpa only [V,slot,Fin.cases_succ,Fin.addCases_left] using z
    exact compact_zero_limit_of_zero_profile_seven _ _ _ pg (Lτ _ _ (pk (ix u)).weightL)
      (fun h=>by rw [←congrFun Z0 h];exact Lτ _ _ ((pk (ix u)).valL h))
  have mixed (u : Fin 4) (b : R) (bp : 0<b) (wz : (pk (ix u)).weight=0) (hz : Ω=0)
      (opp : x=(fun a=> -(b*(pk (ix u)).val a)))
      (side : RelativeScoreTail
        (fun t=>dot (coordinates (fun i=>Z (τ t) (M i)) (act.θ (σ t)))
            (coordinates (fun i=>Z (τ t) (A (ix u) i)) ((pk (ix u)).α (τ t))))
        (fun t=>dot (P t) (orthogonalResidual (fun i=>W (τ t) ((pk (ix u)).p i)) ((pk (ix u)).h (τ t))
            (coordinates (fun i=>Z (τ t) (A (ix u) i)) ((pk (ix u)).α (τ t))))) K)
      (other : ∀ u',u'≠u→slot u'≠i ∧ slot u'≠j) : Nonempty (StableGroupTargetWitness 4 good Z F) := by
    apply five_pairs_post_guard_mixed_opposed_targets_seven W W0 WL Z o good s K H Q S G K0 sp frame
      A ag ai dis D dg da F fg fa df ω v az l lp lz cA cp opp_orig ep dp _ _ ao pk r (ix u) (Ne.symm (ir u)) wz
      _ _ act σ ss P (fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0) (fun _=>compact_weight_positive _ _)
      (hz ▸ ΩL) x b bp opp xL xG side iw iv _ fz
    · rw [←funext Eeq];exact EI
    · simpa only [Eeq] using ED
    · intro j
      simpa only [Eeq] using be (ix u) (ir u) j
    · exact bd (ix u) (ir u)
    · intro j jnr jnu a
      obtain h|⟨k,h⟩ := spare_four_of_five_coversSevenResidual r j
      · exact (jnr h).elim
      · rw [h]
        have ne : k≠u := fun e=>jnu (h.trans (congrArg ix e))
        exact zeros k (other k ne).1 (other k ne).2 a
  apply Or.inr
  rcases five_pair_line_zero_weight_labels Ω (fun i=>(pk (ix i)).weight) i j ij iz jz with
    ⟨rfl,u,hu,hz,wz⟩|⟨rfl,u,hu,hz,wz⟩|⟨u,w,uw,hu,hw,uz,wz⟩
  · have exactOpp : x=(fun a=> -(b*(pk (ix u)).val a)) := by
      funext a
      have H := oppij a
      change V _ a+b*V _ a=0 at H
      rw [hu] at H
      have E : V 0 a=x a := rfl
      have E' : V (slot u) a=(pk (ix u)).val a := by simp only [V,slot,Fin.cases_succ,Fin.addCases_left]
      rw [E,E'] at H
      grind only
    have side := cross 0 j ij
    rw [hu] at side
    exact mixed u b bp wz hz exactOpp
      (by simpa only [P,Fin.cases_zero,Fin.cases_succ,Fin.addCases_left] using side)
      (fun u' ne=>⟨sz _,fun h=>ne (slotI (h.trans hu))⟩)
  · have non := inverse_positive_of_positive _ bp
    have exactOpp : x=(fun a=> -((1/b)*(pk (ix u)).val a)) := by
      funext a
      have H := oppij a
      change V _ a+b*V _ a=0 at H
      rw [hu] at H
      have E : V 0 a=x a := rfl
      have E' : V (slot u) a=(pk (ix u)).val a := by simp only [V,slot,Fin.cases_succ,Fin.addCases_left]
      rw [E,E'] at H
      have linear := congrArg (fun x:R=>x*(1/b)) H
      have C := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show b≠0 by grind only)
      grind only
    have side := cross 0 i (Ne.symm ij)
    rw [hu] at side
    exact mixed u (1/b) non wz hz exactOpp
      (by simpa only [P,Fin.cases_zero,Fin.cases_succ,Fin.addCases_left] using side)
      (fun u' ne=>⟨fun h=>ne (slotI (h.trans hu)),sz _⟩)
  · let it := spare_two_of_four u w
    have tu t : it t≠u := (spare_two_of_four_valid u w t uw).1
    have tw t : it t≠w := (spare_two_of_four_valid u w t uw).2
    have iti : Function.Injective it := fun a b e=>spare_two_of_four_injective u w a b uw e
    have cov j' : j'=r ∨ j'=ix u ∨ j'=ix w ∨ ∃ l,j'=ix (it l) := by
      rcases spare_four_of_five_coversSevenResidual r j' with e|⟨i,e⟩
      · exact Or.inl e
      · rcases spare_two_of_four_covers u w i uw with h|h|⟨l,h⟩
        · exact Or.inr (Or.inl (e.trans (congrArg ix h)))
        · exact Or.inr (Or.inr (Or.inl (e.trans (congrArg ix h))))
        · exact Or.inr (Or.inr (Or.inr ⟨l,e.trans (congrArg ix h)⟩))
    have ov a : (pk (ix u)).val a+b*(pk (ix w)).val a=0 := by
      have H := oppij a
      rw [hu,hw] at H
      simpa only [V,Fin.cases_succ,Fin.addCases_left] using H
    obtain ⟨Ωp,zp⟩ := later 0 (fun e=>sz u (hu.symm.trans e.symm)) (fun e=>sz w (hw.symm.trans e.symm))
    have Ωp : 0<Ω := by simpa only [g,Fin.cases_zero] using Ωp
    have zp : x=(fun _=>0) := by simpa only [V,Fin.cases_zero] using zp
    have zeroM := compact_zero_limit_of_zero_profile_seven P _ Ω Ωp ΩL
      (fun i=>by rw [←congrFun zp i];exact xL i)
    have frτ := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G τ ts frame
    let pτ := fun i=>(pk i).rebase τ ts
    obtain ⟨T⟩ := five_pairs_post_guard_two_retained_targets_seven
      (fun t=>W (τ t)) W0 (fun i j=>Lτ _ _ (WL i j)) (fun t=>Z (τ t)) o good
      (fun t=>s (τ t)) K H Q S G K0 (fun t=>sp (τ t)) frτ A ag ai dis D dg da F fg fi fa df ω v az dz l lp lz
      cA cp opp_orig ep dp (by rw [←funext Eeq];exact EI) (by simpa only [Eeq] using ED) ao pτ
      r (ix u) (ix w) (Ne.symm (ir u)) (Ne.symm (ir w)) (fun e=>uw (ii e))
      (fun t=>ix (it t)) (fun a b e=>iti (ii e)) (fun t=>ir (it t))
      (fun t e=>tu t (ii e)) (fun t e=>tw t (ii e)) cov uz wz wz_orig
      (fun k=>by simpa only [Eeq,pτ,PairCoveringCompactOnUniversalResidual.rebase] using be (ix w) (ir w) k) (bd (ix w) (ir w)) b bp ov c cpos (funext vo)
      (fun t=>act.θ (σ t)) (fun t j=>le_of_lt (act.tp _ _)) (fun t=>act.tm _) head
      (fun D h=>Lτ _ _ (iw D h)) (fun D h j=>Lτ _ _ (iv D h j)) zeroM
      (fun t=>zeros (it t) (fun e=>tu t (slotI (e.trans hu))) (fun e=>tw t (slotI (e.trans hw)))) fz
    exact ⟨⟨(fun t=>τ (T.σ t)),strict_steps_compose_sequences τ T.σ ts T.ss,
      T.arity,T.A,T.ag,T.aa,T.af,T.α,T.ap,T.am,T.edges⟩⟩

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
