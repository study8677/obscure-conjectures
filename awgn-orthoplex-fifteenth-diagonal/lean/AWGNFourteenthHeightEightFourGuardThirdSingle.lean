import AWGNTwoHeadGuardCircuitWeightSplit
import AWGNFourteenthHeightEightSecondaryMixedAnySparesPair
import AWGNFinitePositiveCircuitReindex

import AWGNFourteenthRepeatedFamilyRetainedTwoHeightEight
import AWGNFourteenthHeightEightHeadAbsorbsAllSpares
import AWGNFourteenthHeightEightFourGuardTwoActivatedSingleOnly
import AWGNFourteenthRepeatedOneAfterFamilyScheduled
import AWGNFourteenthHeightEightActivatedThenOneSpareLocalOnly

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 37000000 in
theorem LowSomeGuardsInitialActivationSevenResidual.height_eight_four_guard_repeated_third_single {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q} {d : Fin 1→Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+7)→R}
    (H0 : LowSomeGuardsInitialActivationSevenResidual B i j d P y) (g : Fin B.b) (l : Fin 2→Fin B.b) (li : Function.Injective l) (ij : i≠j)
    (dl : ∀ k a,d k≠l a) (gl' : ∀ a,g≠l a)
    (dort : ∀ k a,dot (v (B.D (d k))) (v (B.D (l a)))=0)
    (gort : ∀ a,dot (v (B.D g)) (v (B.D (l a)))=0)
    (rank : B.k i+B.k j=2) (iz : (P.cov i).pk.weight=0)
    (r : Fin 1→R) (rp : ∀ k,0<r k) (relA : (P.cov i).pk.val=(fun u=> -(coordinates (fun k=>v (B.D (d k))) r u)))
    (χ : Nat→Nat) (cs : StrictSteps χ) (O : HistoricalCompactOn H0.stage P.W0 ω v χ)
    (oz : O.weight=0) (r' : R) (rp' : 0<r') (anti : ∀ u,O.val u+r'*v (B.D g) u=0)
    (J0 : Nat)
    (H : LowSomeGuardsInitialActivationSevenResidual B i j (Fin.addCases (motive:=fun _=>Fin B.b) d (fun _ : Fin 1=>g)) P y)
    (timeH : ∀ t,H.stage.σ t=H0.stage.σ (χ (t+J0)))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (third : H.FourGuardTwoActivatedSingleResidual l) :
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSevenResidual base Z B.F (f+1) ∨
    ∃ (k k' : Fin 2),k≠k' ∧ dot (v (B.D (l k))) (v (B.D (l k')))=0 ∧
      (∃ (σ : Nat→Nat) (_ : StrictSteps σ) (O₂ : HistoricalCompactOn H.stage P.W0 ω v σ),
      let p := (P.cov j).pk
      (O₂.weight=0 ∧ ∃ u:R,0<u ∧ (∀ a,O₂.val a+u*v (B.D (l k)) a=0) ∧
        (∀ f,dot (v (B.D (l k))) (y f)=0) ∧ dot (v (B.D (l k))) p.val=0)
      ∨ (p.weight=0 ∧ ∃ u:R,0<u ∧ (∀ a,p.val a+u*v (B.D (l k)) a=0) ∧ (∀ f,dot (v (B.D (l k))) (y f)=0))) := by
  obtain ⟨σ,ss,O₂,a,I,coeff,_lo,_hi,Ii,Iz,cp,cz,bas,ort,_full,use,no⟩ := third
  let p := (P.cov j).pk
  let V : Fin (2+(2+f))→Fin (n+7)→R := Fin.addCases (Fin.cases O₂.val (fun _ : Fin 1=>p.val))
    (Fin.addCases (fun k=>v (B.D (l k))) y)
  let w := extendRegularWeight I coeff
  let X : Fin 2→Fin (n+7)→R := Fin.cases O₂.val (fun _ : Fin 1=>p.val)
  let G := fun k=>v (B.D (l k))
  let XX (j : Fin 2) := Fin.castAdd (2+f) j
  let GG (k : Fin 2) := Fin.natAdd 2 (Fin.castAdd f k)
  let FF (k : Fin f) := Fin.natAdd 2 (Fin.natAdd 2 k)
  have GI : CoordinateIndependent G := independent_injective_owner_subframe _ B.dd l (fun _ _ h=>li h)
  obtain ⟨w0,wf,wg,head,_,wm,wo,_wb⟩ := two_head_guard_circuit_weight_split X G y
    (Fin.cases O₂.weight (fun _ : Fin 1=>p.weight)) GI I Ii coeff cp Iz cz bas ort use
  have wa : (∀ j,0<w j ↔ ∃ i,I i=j) := (positive_circuit_weight_view V I Ii coeff cp cz bas ort).2.2.1
  obtain ⟨i0,k0,hit⟩ := use
  have kp : 0<w (GG k0) := (wa _).2 ⟨i0,hit⟩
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
  by_cases all : ∀ k,0<w (GG k)
  · have scale (x : Fin (n+7)→R) (u : R) (up : 0<u)
        (sum : ∀ p,u*x p+coordinates G (fun k=>w (GG k)) p=0) :
        x=(fun p=> -(coordinates G (fun k=>w (GG k)/u) p)) := by
      funext p
      have e : (fun k=>w (GG k)/u)=(fun k=>(1/u)*w (GG k)) := funext (fun k=>by grind only)
      rw [e,AwgnFieldProjection.coordinates_scale]
      have h := congrArg (fun z:R=>z*(1/u)) (sum p)
      have g := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show u≠0 by grind only)
      grind only
    have A' : (P.cov i).pk.val=(fun u=>(-r 0)*v (B.D (d 0)) u) := by
      funext u
      have h := congrFun relA u
      simpa only [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero,
        show ∀ z z' : R,-(z*z')=(-z)*z' by intro z z';grind only] using h
    have guardA k : dot (G k) (P.cov i).pk.val=0 := by
      rw [A',dot_scale_right_real,dot_comm (G k),show dot (v (B.D (d 0))) (G k)=0 from dort 0 k,AwgnFieldToolkit.mul_zero]
    rcases only with ⟨ap,bz⟩|⟨az,bp⟩
    · have rr u : α*O₂.val u+coordinates G (fun k=>w (GG k)) u=0 := by
        have M := wm u
        change α*O₂.val u+β*p.val u+coordinates G (fun k=>w (GG k)) u=0 at M
        simpa only [bz,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero] using M
      exact (H.height_eight_head_absorbs_all_spares_then_final_line l li
        (fun a b=>Fin.addCases (m:=1) (n:=1) (motive:=fun a=>Fin.addCases (motive:=fun _=>Fin B.b) d (fun _ : Fin 1=>g) a≠l b)
          (fun k=>by simpa only [Fin.addCases_left] using dl k b)
          (fun _=>by simpa only [Fin.addCases_right] using gl' b) a)
        (fun a b=>Fin.addCases (m:=1) (n:=1) (motive:=fun a=>dot (v (B.D (Fin.addCases (motive:=fun _=>Fin B.b) d (fun _ : Fin 1=>g) a))) (v (B.D (l b)))=0)
          (fun k=>by simpa only [Fin.addCases_left] using dort k b)
          (fun _=>by simpa only [Fin.addCases_right] using gort b) a)
        (by omega) σ ss O₂ (wg 0 ap) _ (fun k=>(dual_positive_quantities_nonzero _ _ (all k) ap).2.2.2)
        (scale _ _ ap rr) (fun k=>oy k (all k)) (fun k=>oj bz k (all k)) K0 sp yl).imp id Or.inl
    · have rr u : β*p.val u+coordinates G (fun k=>w (GG k)) u=0 := by
        have M := wm u
        change α*O₂.val u+β*p.val u+coordinates G (fun k=>w (GG k)) u=0 at M
        simpa only [az,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_add] using M
      exact (H0.height_eight_retained_absorbs_two_after_repeated_family g l li ij dl gl' dort gort rank iz (wg 1 bp)
        r rp relA χ cs O oz r' rp' anti J0 H timeH _
        (fun k=>(dual_positive_quantities_nonzero _ _ (all k) bp).2.2.2) (scale _ _ bp rr) guardA
        (fun k=>oy k (all k)) K0 sp yl).imp id Or.inl
  obtain ⟨k',non⟩ := Classical.not_forall.mp all
  have zz : w (GG k')=0 := by
    have hh := w0 (GG k')
    grind only
  have kk : k0≠k' := by
    intro h
    rw [h,zz] at kp
    grind only
  have guardOr : dot (G k0) (G k')=0 := by
    have H := wo (GG k0) (GG k') kp zz
    simpa only [X,G,GG,Fin.addCases_left,Fin.addCases_right] using H
  have dim j : coordinates G (fun k=>w (GG k)) j=w (GG k0)*G k0 j := by
    rw [awgn_coordinates_two]
    have both : ∀ j : Fin 2,j=0 ∨ j=1 := by decide
    rcases both k0 with rfl|rfl <;> rcases both k' with rfl|rfl
    · exact False.elim (kk rfl)
    · rw [zz,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero]
    · rw [zz,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_add]
    · exact False.elim (kk rfl)
  let η := w (GG k0)
  have rel u : α*O₂.val u+β*p.val u+η*G k0 u=0 := by
    have M := wm u
    change α*O₂.val u+β*p.val u+coordinates G (fun k=>w (GG k)) u=0 at M
    simpa only [dim,η] using M
  rcases only with ⟨ap,bz⟩|⟨az,bp⟩
  · have h u : O₂.val u+(η/α)*G k0 u=0 := by
      have h := awgn_normalize_quad α η 0 0 (O₂.val u) (G k0 u) 0 0 ap (by
        have h := rel u;rw [bz] at h;grind only)
      simpa only [AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero] using h
    exact Or.inr (Or.inr ⟨k0,k',kk,guardOr,σ,ss,O₂,Or.inl
      ⟨wg 0 ap,η/α,(dual_positive_quantities_nonzero _ _ kp ap).2.2.2,h,oy _ kp,oj bz _ kp⟩⟩)
  · have h u : p.val u+(η/β)*G k0 u=0 := by
      have h := awgn_normalize_quad β η 0 0 (p.val u) (G k0 u) 0 0 bp (by
        have h := rel u;rw [az] at h;grind only)
      simpa only [AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero] using h
    exact Or.inr (Or.inr ⟨k0,k',kk,guardOr,σ,ss,O₂,Or.inr
      ⟨wg 1 bp,η/β,(dual_positive_quantities_nonzero _ _ kp bp).2.2.2,h,oy _ kp⟩⟩)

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
