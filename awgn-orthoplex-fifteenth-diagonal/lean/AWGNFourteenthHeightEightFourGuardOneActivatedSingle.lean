import AWGNTwoHeadGuardCircuitWeightSplit
import AWGNFourteenthHeightEightSecondaryMixedAnySparesPair
import AWGNFinitePositiveCircuitReindex

import AWGNFourteenthHeightEightFourGuardOneActivatedAllSingleHead
import AWGNFourteenthRetainedTwoDisjointSpareHeightEight

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 25000000 in
theorem LowSomeGuardsInitialActivationSevenResidual.height_eight_four_guard_one_activated_single_head {m n f h a : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q} {d : Fin 1→Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+7)→R}
    (H : LowSomeGuardsInitialActivationSevenResidual B i j d P y) (l : Fin 3→Fin B.b) (li : Function.Injective l)
    (dl : ∀ k u,d k≠l u) (cross : ∀ k u,dot (v (B.D (d k))) (v (B.D (l u)))=0)
    (rank : B.k i+B.k j=2) (ij : i≠j) (iz : (P.cov i).pk.weight=0)
    (r : Fin 1→R) (rp : ∀ k,0<r k) (relA : (P.cov i).pk.val=(fun u=> -(coordinates (fun k=>v (B.D (d k))) r u)))
    (σ : Nat→Nat) (ss : StrictSteps σ) (O : HistoricalCompactOn H.stage P.W0 ω v σ)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (I : Fin (a+1)→Fin (2+(3+f))) (Ii : Function.Injective I) (c : Fin (a+1)→R) (cp : ∀ i,0<c i) :
    let p := (P.cov j).pk
    let V : Fin (2+(3+f))→Fin (n+7)→R := Fin.addCases (Fin.cases O.val (fun _ : Fin 1=>p.val))
      (Fin.addCases (fun k=>v (B.D (l k))) y)
    let g : Fin (2+(3+f))→R := Fin.addCases (Fin.cases O.weight (fun _ : Fin 1=>p.weight))
      (Fin.addCases (fun _ : Fin 3=>0) (fun _ : Fin f=>1))
    (∀ i,g (I i)=0) → coordinates (fun i=>V (I i)) c=(fun _=>0) →
    (∀ j,CoordinateIndependent (fun i=>V (I (omitFamilyIndex j i)))) →
    (∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0) →
    (∃ i k,I i=Fin.natAdd 2 (Fin.castAdd f k)) →
    let w := extendRegularWeight I c
    ¬(0<w (Fin.castAdd (3+f) (0:Fin 2)) ∧ 0<w (Fin.castAdd (3+f) (1:Fin 2))) →
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+1)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSevenResidual base Z B.F (f+1) ∨
    ∃ (b : Nat) (d₂ : Fin b→Fin B.b) (l₂ : Fin (3-b)→Fin B.b) (u : Fin b→R),
      (b=1 ∨ b=2) ∧ Function.Injective d₂ ∧ Function.Injective l₂ ∧
      (∀ k a,d₂ k≠l₂ a) ∧ (∀ k a,d k≠d₂ a) ∧ (∀ k a,d k≠l₂ a) ∧
      (∀ k a,dot (v (B.D (d k))) (v (B.D (d₂ a)))=0) ∧
      (∀ k a,dot (v (B.D (d k))) (v (B.D (l₂ a)))=0) ∧
      (∀ k a,dot (v (B.D (d₂ k))) (v (B.D (l₂ a)))=0) ∧
      (∀ k,0<u k) ∧ (∀ k f,dot (v (B.D (d₂ k))) (y f)=0) ∧
      ((O.weight=0 ∧ O.val=(fun j=> -(coordinates (fun k=>v (B.D (d₂ k))) u j)) ∧
        (∀ k,dot (v (B.D (d₂ k))) p.val=0)) ∨
      (b=1 ∧ p.weight=0 ∧ p.val=(fun j=> -(coordinates (fun k=>v (B.D (d₂ k))) u j)))) := by
  intro p V g Iz cz bas ort use w no
  let X : Fin 2→Fin (n+7)→R := Fin.cases O.val (fun _ : Fin 1=>p.val)
  let G := fun k=>v (B.D (l k))
  let XX (j : Fin 2) := Fin.castAdd (3+f) j
  let GG (k : Fin 3) := Fin.natAdd 2 (Fin.castAdd f k)
  let FF (k : Fin f) := Fin.natAdd 2 (Fin.natAdd 3 k)
  have GI : CoordinateIndependent G := independent_injective_owner_subframe _ B.dd l (fun _ _ h=>li h)
  obtain ⟨w0,wf,wg,head,_,wm,wo,_wb⟩ := two_head_guard_circuit_weight_split X G y
    (Fin.cases O.weight (fun _ : Fin 1=>p.weight)) GI I Ii c cp Iz cz bas ort use
  have wa : (∀ j,0<w j ↔ ∃ i,I i=j) := (positive_circuit_weight_view V I Ii c cp cz bas ort).2.2.1
  obtain ⟨i0,k0,hit⟩ := use
  have kp : 0<w (GG k0) := (wa _).2 ⟨i0,hit⟩
  obtain ⟨b,e,be,bp0,D,L,Di,Li,Dp,Lz,sep,join⟩ :=
    finite_guard_support_partition G (fun k=>w (GG k)) (fun k=>w0 (GG k)) ⟨k0,kp⟩
  let α := w (XX 0)
  let β := w (XX 1)
  have av : 0<α ∨ 0<β := head
  have only : (0<α ∧ β=0) ∨ (α=0 ∧ 0<β) := by
    have a0 := w0 (XX 0)
    have b0 := w0 (XX 1)
    change 0≤α at a0
    change 0≤β at b0
    change ¬(0<α ∧ 0<β) at no
    grind only
  have vD k : V (GG k)=G k := by simp only [V,GG,G,Fin.addCases_left,Fin.addCases_right]
  have vF k : V (FF k)=y k := by simp only [V,FF,Fin.addCases_right]
  have vX : V (XX 1)=p.val := rfl
  have oy k (pk : 0<w (GG k)) f : dot (G k) (y f)=0 := by
    have H := wo (GG k) (FF f) pk (wf f)
    simpa only [X,G,GG,FF,Fin.addCases_left,Fin.addCases_right] using H
  have oj (z : β=0) k (pk : 0<w (GG k)) : dot (G k) p.val=0 := by
    have H := wo (GG k) (XX 1) pk z
    simpa only [X,G,GG,XX,Fin.addCases_left,Fin.addCases_right,show (1:Fin 2)=(0:Fin 1).succ from rfl,Fin.cases_succ] using H
  have orth k v : dot (G (D k)) (G (L v))=0 := by
    have H := wo (GG (D k)) (GG (L v)) (Dp k) (Lz v)
    simpa only [X,G,GG,Fin.addCases_left,Fin.addCases_right] using H
  by_cases all : ∀ k,0<w (GG k)
  · rcases H.height_eight_four_guard_one_activated_all_single_head l li dl cross rank ij iz r rp relA σ ss O α β only
      (fun k=>w (GG k)) all wm (wg 0) (wg 1) (fun z k=>oj z k (all k)) (fun k=>oy k (all k)) K0 sp yl with two|one
    · exact Or.inr (Or.inl two)
    · exact Or.inr (Or.inr (Or.inl one))
  have epos : 0<e := by
    by_cases ez : e=0
    · subst e
      have b3 : b=3 := by omega
      subst b
      exact False.elim (all (fun k=>let ⟨j,eq⟩:=fin_self_injection_surjective D Di k;eq ▸ Dp j))
    · omega
  have eq : e=3-b := by omega
  subst e
  let g' := fun k=>l (D k)
  let t' := fun k=>l (L k)
  have gi : Function.Injective g' := fun _ _ z=>Di (li z)
  have ti : Function.Injective t' := fun _ _ z=>Li (li z)
  have gt k h : g' k≠t' h := fun e=>sep k h (li e)
  have rel (x : Fin (n+7)→R) (v : R) (vp : 0<v)
      (rr : ∀ a,v*x a+coordinates G (fun k=>w (GG k)) a=0) :
      x=(fun a=> -(coordinates (fun k=>G (D k)) (fun k=>w (GG (D k))/v) a)) := by
    funext j
    have E : (fun k=>w (GG (D k))/v)=(fun k=>(1/v)*w (GG (D k))) := by funext k;grind only
    rw [E,AwgnFieldProjection.coordinates_scale]
    have h := rr j
    rw [join] at h
    have J := congrArg (fun q:R=>q*(1/v)) h
    have C := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show v≠0 by grind only)
    grind only
  rcases only with ⟨ap,bz⟩|⟨az,bp⟩
  · have rr a : α*O.val a+coordinates G (fun k=>w (GG k)) a=0 := by
      have M := wm a
      change α*O.val a+β*p.val a+coordinates G (fun k=>w (GG k)) a=0 at M
      simpa only [bz,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero] using M
    exact Or.inr (Or.inr (Or.inr ⟨b,g',t',_,by omega,gi,ti,gt,(fun k a=>dl k (D a)),(fun k a=>dl k (L a)),
      (fun k a=>cross k (D a)),(fun k a=>cross k (L a)),orth,
      (fun k=>(dual_positive_quantities_nonzero _ _ (Dp k) ap).2.2.2),(fun k=>oy _ (Dp k)),
      Or.inl ⟨wg 0 ap,rel _ _ ap rr,fun k=>oj bz _ (Dp k)⟩⟩))
  · have rr a : β*p.val a+coordinates G (fun k=>w (GG k)) a=0 := by
      have M := wm a
      change α*O.val a+β*p.val a+coordinates G (fun k=>w (GG k)) a=0 at M
      simpa only [az,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_add] using M
    let u := fun k=>w (GG (D k))/β
    have up k : 0<u k := (dual_positive_quantities_nonzero _ _ (Dp k) bp).2.2.2
    have re : p.val=(fun a=> -(coordinates (fun k=>v (B.D (g' k))) u a)) := rel _ _ bp rr
    by_cases b1 : b=1
    · exact Or.inr (Or.inr (Or.inr ⟨b,g',t',u,Or.inl b1,gi,ti,gt,(fun k a=>dl k (D a)),(fun k a=>dl k (L a)),
        (fun k a=>cross k (D a)),(fun k a=>cross k (L a)),orth,up,(fun k=>oy _ (Dp k)),Or.inr ⟨b1,wg 1 bp,re⟩⟩))
    · have b2 : b=2 := by omega
      subst b
      have guardA k : dot (v (B.D (g' k))) (P.cov i).pk.val=0 := by
        have A : (P.cov i).pk.val=(fun a=>(-r 0)*v (B.D (d 0)) a) := by
          funext a
          have he := congrFun relA a
          simpa only [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero,
            show ∀ x y : R,-(x*y)=(-x)*y by intro x y;grind only] using he
        rw [A,dot_scale_right_real,dot_comm (v (B.D (g' k))),show dot (v (B.D (d 0))) (v (B.D (g' k)))=0 from cross 0 (D k),
          AwgnFieldToolkit.mul_zero]
      exact H.height_eight_retained_two_absorbs_proper_subset_last_spare_complete g' gi ij
        (fun k a=>dl k (D a)) (fun k a=>cross k (D a)) (by omega) iz (wg 1 bp) r rp relA u up re
        guardA (fun k=>oy _ (Dp k)) (t' 0) (fun k=>dl k (L 0)) (fun k=>gt k 0)
        (fun k=>cross k (L 0)) (fun k=>orth k 0) K0 sp yl |>.imp id (fun z=>z.imp id Or.inl)

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
