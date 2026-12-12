import AWGNSecondDifferenceNormalizer
import AWGNSecondBalanceRelativeAdjustment
import AWGNSecondBalancePrimaryWeightRates

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum finSum_succ finSum_zero_size)
open AwgnFieldToolkit (mul_nonneg le_of_lt)

def secondTripleVector {d : Nat} (A : Fin 2→Fin d→R) (B : Fin d→R) : Fin 3→Fin d→R :=
  Fin.addCases (m:=2) (n:=1) A (fun _ : Fin 1=>B)

theorem dot_two_coordinate_mix {d : Nat} (e : Fin d→R) (Z : Fin 2→Fin d→R) (a : Fin 2→R) :
    dot e (coordinates Z a)=a 0*dot e (Z 0)+a 1*dot e (Z 1) := by
  rw [AwgnFieldProjection.dot_coordinates,finSum_succ,finSum_succ,finSum_zero_size,AwgnFieldToolkit.add_zero]
  rfl

theorem dot_three_coordinate_mix {d : Nat} (e : Fin d→R) (Z : Fin 3→Fin d→R) (a : Fin 3→R) :
    dot e (coordinates Z a)=a 0*dot e (Z 0)+(a 1*dot e (Z 1)+a 2*dot e (Z 2)) := by
  rw [AwgnFieldProjection.dot_coordinates,finSum_succ,finSum_succ,finSum_succ,
    finSum_zero_size,AwgnFieldToolkit.add_zero]
  rfl

theorem relative_adjustment_bounds (x a : R) (ap : 0<a)
    (hp : x/a-0<1/2) (hn : 0-x/a<1/2) :
    (a/2≤a+x ∧ a+x≤2*a) ∧ (a/2≤a-x ∧ a-x≤2*a) := by
  have eq : (x/a)*a=x := AwgnFieldToolkit.div_mul_cancel (b:=a) (by grind only)
  have U := AwgnFieldToolkit.mul_le_mul_of_nonneg_right (show x/a≤1/2 by grind only) (le_of_lt ap)
  have L := AwgnFieldToolkit.mul_le_mul_of_nonneg_right (show -(1/2:R)≤x/a by grind only) (le_of_lt ap)
  rw [eq] at U L
  exact ⟨⟨by grind only,by grind only⟩,⟨by grind only,by grind only⟩⟩

theorem positive_ratio_of_convex_component (r c : R) (cp : 0<c) (c1 : c≤1) (eq : c*(1+r)=r) : 0<r := by
  by_cases H : 0<r
  · exact H
  · have T := mul_nonneg (show 0≤ -r by grind only) (show 0≤1-c by grind only)
    grind only

set_option maxHeartbeats 400000 in
theorem chosen_second_balance_tail
    (α : Nat→Fin 2→R) (h₀ h₁ h₂ g₀ g₁ g₂ r x : Nat→R)
    (α0 : ∀ t i,0<α t i)
    (xx0 : RealConverges (fun t=>x t/α t 0) 0)
    (xx1 : RealConverges (fun t=>x t/α t 1) 0)
    (J : Nat) (HJ : ∀ t,J≤t→∃ A B C : R,(0<A ∧ 0<B ∧ 0<C) ∧ A+B+C=1 ∧
      A*h₀ t+B*h₁ t+C*h₂ t=0 ∧ A*g₀ t+B*g₁ t+C*g₂ t=0 ∧
      A*(1+r t)=α t 0+x t ∧ B*(1+r t)=α t 1-x t ∧ C*(1+r t)=r t) :
    ∃ J : Nat,∃ γ : Nat→Fin 3→R,∃ θ : Nat→Fin 2→R,
      (∀ t i,0<γ t i) ∧ (∀ t,finSum (γ t)=1) ∧
      (∀ t i,α (t+J) i/2≤θ t i ∧ θ t i≤2*α (t+J) i) ∧ (∀ t,0<r (t+J)) ∧
      (∀ t i,γ t (Fin.castAdd 1 i)*(1+r (t+J))=θ t i) ∧ (∀ t,γ t 2*(1+r (t+J))=r (t+J)) ∧
      (∀ t,γ t 0*h₀ (t+J)+(γ t 1*h₁ (t+J)+γ t 2*h₂ (t+J))=0) ∧
      (∀ t,γ t 0*g₀ (t+J)+(γ t 1*g₁ (t+J)+γ t 2*g₂ (t+J))=0) := by
  classical
  obtain ⟨N0,T0⟩ := xx0 (1/2) (by grind only)
  obtain ⟨N1,T1⟩ := xx1 (1/2) (by grind only)
  let J0 := J+N0+N1
  let sh := fun t=>t+J0
  have pick t := HJ (sh t) (by dsimp [sh,J0];omega)
  let a := fun t=>Classical.choose (pick t)
  let b := fun t=>Classical.choose (Classical.choose_spec (pick t))
  let c' := fun t=>Classical.choose (Classical.choose_spec (Classical.choose_spec (pick t)))
  have pack t := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (pick t)))
  let γ : Nat→Fin 3→R := fun t=>Fin.addCases (m:=2) (n:=1) (Fin.cases (a t) (fun _=>b t)) (fun _ : Fin 1=>c' t)
  let θ : Nat→Fin 2→R := fun t=>Fin.cases (α (sh t) 0+x (sh t)) (fun _=>α (sh t) 1-x (sh t))
  have θp t i : α (sh t) i/2≤θ t i ∧ θ t i≤2*α (sh t) i := by
    have Q0 := T0 (sh t) (by dsimp [sh,J0];omega)
    have Q1 := T1 (sh t) (by dsimp [sh,J0];omega)
    refine Fin.cases ?_ (fun i=>?_) i
    · exact (relative_adjustment_bounds _ _ (α0 (sh t) 0) Q0.1 Q0.2).1
    · have E : i=0 := Fin.ext (by omega)
      rw [E]
      exact (relative_adjustment_bounds _ _ (α0 (sh t) 1) Q1.1 Q1.2).2
  have Rpos t : 0<r (sh t) := by
    have h := (pack t).1.2.2
    have A := (pack t).1.1
    have B := (pack t).1.2.1
    have m := (pack t).2.1
    have z := (pack t).2.2.2.2.2.2
    have c1 : c' t≤1 := by
      change 0<a t at A
      change 0<b t at B
      change a t+b t+c' t=1 at m
      grind only
    exact positive_ratio_of_convex_component _ _ h c1 z
  have γpos t (i : Fin 3) : 0<γ t i := by
    refine Fin.addCases (m:=2) (n:=1) (fun j=>?_) (fun _=>?_) i
    · refine Fin.cases ?_ (fun _=>?_) j
      · exact (pack t).1.1
      · simpa only [γ,Fin.addCases_left,Fin.cases_succ,b] using (pack t).1.2.1
    · simpa only [γ,Fin.addCases_right,c'] using (pack t).1.2.2
  have γmass t : finSum (γ t)=1 := by
    rw [AwgnFieldProjection.finSum_partition (m:=2) (k:=1)]
    simp only [γ,Fin.addCases_left,Fin.addCases_right]
    rw [finSum_succ,finSum_succ,finSum_zero_size,AwgnFieldToolkit.add_zero,
      finSum_succ,finSum_zero_size,AwgnFieldToolkit.add_zero]
    exact (pack t).2.1
  refine ⟨J0,γ,θ,γpos,γmass,θp,Rpos,?_,?_,?_,?_⟩
  · intro t i
    refine Fin.cases ?_ (fun i=>?_) i
    · exact (pack t).2.2.2.2.1
    · simpa only [γ,θ,Fin.addCases_left,Fin.cases_succ,b,sh] using (pack t).2.2.2.2.2.1
  · intro t
    exact (pack t).2.2.2.2.2.2
  · intro t
    have R' := (pack t).2.2.1
    change a t*h₀ (sh t)+b t*h₁ (sh t)+c' t*h₂ (sh t)=0 at R'
    change a t*h₀ (sh t)+(b t*h₁ (sh t)+c' t*h₂ (sh t))=0
    grind only
  · intro t
    have R' := (pack t).2.2.2.1
    change a t*g₀ (sh t)+b t*g₁ (sh t)+c' t*g₂ (sh t)=0 at R'
    change a t*g₀ (sh t)+(b t*g₁ (sh t)+c' t*g₂ (sh t))=0
    grind only

set_option maxHeartbeats 2400000 in
theorem second_physical_reference_weights {d : Nat}
    (old new : Nat→Fin 2→Fin d→R) (B P P' E G : Nat→Fin d→R)
    (α : Nat→Fin 2→R) (w uB s : Nat→R) (u : Nat→Fin 2→R)
    (v : Fin 2→Fin d→R) (q : Fin d→R) (c cA : R)
    (w0 : ∀ t,0<w t) (uB0 : ∀ t,0<uB t) (u0 : ∀ t i,0<u t i)
    (α0 : ∀ t i,0<α t i) (αmass : ∀ t,finSum (α t)=1)
    (cp : 0<c) (cAp : 0<cA) (op : ∀ j,v 1 j= -(cA*v 0 j))
    (vp : 0<dot (v 0) (v 0)) (qp : 0<dot q q) (perp : dot (v 0) q=0)
    (oldL : ∀ i j,RealConverges (fun t=>u t i*old t i j) (v i j))
    (newL : ∀ i j,RealConverges (fun t=>u t i*new t i j) (v i j))
    (B_L : ∀ j,RealConverges (fun t=>uB t*B t j) (q j))
    (P_L : ∀ j,RealConverges (fun t=>w t*P t j) (-(c*q j)))
    (Pt_L : ∀ j,RealConverges (fun t=>w t*P' t j) (-(c*q j)))
    (E_L : ∀ j,RealConverges (fun t=>E t j) (v 0 j))
    (G_L : ∀ j,RealConverges (fun t=>G t j) (q j))
    (pdef : ∀ t,P t=coordinates (old t) (α t))
    (ptdef : ∀ t,P' t=coordinates (new t) (α t))
    (bal : ∀ t,dot (E t) (P t)=0)
    (sr : ∀ i,RealConverges (fun t=>s t/u t i) 0) :
    ∃ J : Nat,∃ γ : Nat→Fin 3→R,∃ θ : Nat→Fin 2→R,∃ r : Nat→R,
      (∀ t i,0<γ t i) ∧ (∀ t,finSum (γ t)=1) ∧
      (∀ t i,α (t+J) i/2≤θ t i ∧ θ t i≤2*α (t+J) i) ∧ (∀ t,0<r t) ∧
      (∀ t i,γ t (Fin.castAdd 1 i)*(1+r t)=θ t i) ∧ (∀ t,γ t 2*(1+r t)=r t) ∧
      (∀ t,dot (E (t+J)) (coordinates (secondTripleVector (new (t+J)) (B (t+J))) (γ t))=0) ∧
      (∀ t,dot (G (t+J)) (coordinates (secondTripleVector (new (t+J)) (B (t+J))) (γ t))=0) ∧
      RealConverges (fun t=>w (t+J)*r t/uB (t+J)) c ∧
      (∀ i,RealConverges (fun t=>s (t+J)/(w (t+J)*α (t+J) i)) 0) := by
  classical
  let h := fun t i=>dot (E t) (old t i)
  let H := fun t i=>dot (E t) (new t i)
  let g := fun t i=>dot (G t) (new t i)
  let Hb := fun t=>dot (E t) (B t)
  let Gb := fun t=>dot (G t) (B t)
  let p := dot (v 0) (v 0)
  let q0 := dot (v 0) (v 1)
  let q1 := dot q q
  have vq : ∀ i,dot q (v i)=0 := by
    intro i
    refine Fin.cases ?_ (fun i=>?_) i
    · rwa [dot_comm]
    · have J : i=0 := Fin.ext (by omega)
      rw [J]
      change dot q (v 1)=0
      have N : v 1=(fun j=>(-cA)*v 0 j) := by funext j;rw [op];grind only
      rw [N,dot_scale_right_real,dot_comm q,perp,AwgnFieldToolkit.mul_zero]
  have qneg : q0<0 := by
    have N : v 1=(fun j=>(-cA)*v 0 j) := by funext j;rw [op];grind only
    unfold q0
    rw [N,dot_scale_right_real]
    have P := AwgnFieldToolkit.mul_pos cAp vp
    grind only
  have αtwo t : α t 0+α t 1=1 := by
    have Tot := αmass t
    rwa [finSum_succ,finSum_succ,finSum_zero_size,AwgnFieldToolkit.add_zero] at Tot
  have oldTest t : α t 0*h t 0+α t 1*h t 1=0 := by
    have J := bal t
    rw [pdef,dot_two_coordinate_mix] at J
    exact J
  have stage (Vt : Nat→Fin 2→Fin d→R) (C : Nat→Fin d→R) (v0 : Fin d→R)
      (VL : ∀ i j,RealConverges (fun t=>u t i*Vt t i j) (v i j))
      (CL : ∀ j,RealConverges (fun t=>C t j) (v0 j)) (i : Fin 2) :
      RealConverges (fun t=>u t i*dot (C t) (Vt t i)) (dot v0 (v i)) := by
    have J := limit_dot _ _ _ _ CL (VL i)
    have Eq : (fun t=>dot (C t) (fun j=>u t i*Vt t i j))=(fun t=>u t i*dot (C t) (Vt t i)) := by
      funext t;rw [dot_scale_right_real]
    rwa [Eq] at J
  have oh i : RealConverges (fun t=>u t i*h t i) (dot (v 0) (v i)) := stage old E _ oldL E_L i
  have nh i : RealConverges (fun t=>u t i*H t i) (dot (v 0) (v i)) := stage new E _ newL E_L i
  have ng i : RealConverges (fun t=>u t i*g t i) 0 := by
    have T := stage new G _ newL G_L i
    rwa [vq i] at T
  have hb : RealConverges (fun t=>uB t*Hb t) 0 := by
    have T := limit_dot _ _ _ _ E_L B_L
    have Eq : (fun t=>dot (E t) (fun j=>uB t*B t j))=(fun t=>uB t*Hb t) := by
      funext t;unfold Hb;rw [dot_scale_right_real]
    rwa [Eq,perp] at T
  have gb : RealConverges (fun t=>uB t*Gb t) q1 := by
    have T := limit_dot _ _ _ _ G_L B_L
    have Eq : (fun t=>dot (G t) (fun j=>uB t*B t j))=(fun t=>uB t*Gb t) := by
      funext t;unfold Gb;rw [dot_scale_right_real]
    rwa [Eq] at T
  have e_m : RealConverges (fun t=>w t*(α t 0*H t 0+α t 1*H t 1)) 0 := by
    have T := limit_dot _ _ _ _ E_L Pt_L
    have Eq : (fun t=>dot (E t) (fun j=>w t*P' t j))=(fun t=>w t*(α t 0*H t 0+α t 1*H t 1)) := by
      funext t;rw [dot_scale_right_real,ptdef,dot_two_coordinate_mix]
    have N : (fun j=> -(c*q j))=fun j=>(-c)*q j := by funext j;grind only
    rw [Eq,N,dot_scale_right_real,perp,AwgnFieldToolkit.mul_zero] at T
    exact T
  have g_m : RealConverges (fun t=>w t*(α t 0*g t 0+α t 1*g t 1)) (-(c*q1)) := by
    have T := limit_dot _ _ _ _ G_L Pt_L
    have Eq : (fun t=>dot (G t) (fun j=>w t*P' t j))=(fun t=>w t*(α t 0*g t 0+α t 1*g t 1)) := by
      funext t;rw [dot_scale_right_real,ptdef,dot_two_coordinate_mix]
    have N : (fun j=> -(c*q j))=fun j=>(-c)*q j := by funext j;grind only
    rw [Eq,N,dot_scale_right_real] at T
    dsimp [q1]
    grind only
  have loose := opposite_balanced_macro_little_o (fun t=>old t 0) (fun t=>old t 1) P E
    (fun t=>u t 0) (fun t=>u t 1) (fun t=>α t 0) (fun t=>α t 1) (v 0) (v 1) (v 0)
    cA cAp op vp (oldL 0) (oldL 1) E_L (fun t=>le_of_lt (α0 t 0)) (fun t=>le_of_lt (α0 t 1)) αtwo
    (fun t j=>by rw [pdef];unfold coordinates;rw [finSum_succ,finSum_succ,finSum_zero_size,AwgnFieldToolkit.add_zero];rfl) bal
  have qNZ : ∃ j,q j≠0 := by
    classical
    apply Classical.byContradiction; intro hn
    have zz j : q j=0 := by
      by_cases h : q j=0
      · exact h
      · exact False.elim (hn ⟨j,h⟩)
    have E : q=fun _=>0 := funext zz
    rw [E,AwgnFieldProjection.dot_zero_right] at qp
    grind only
  obtain ⟨j,Jq⟩ := qNZ
  have vNZ : -(c*q j)≠0 := by
    intro H
    by_cases A : 0<q j
    · have L:=AwgnFieldToolkit.mul_pos cp A;grind only
    · have L:=AwgnFieldToolkit.mul_pos cp (show 0< -(q j) by grind only);grind only
  have rat i : RealConverges (fun t=>u t i/w t) 0 := by
    refine Fin.cases ?_ (fun k=>?_) i
    · exact vanishing_to_nonzero_scale_ratio (fun t=>P t j) (fun t=>u t 0) w _ vNZ w0 (loose.1 j) (P_L j)
    · have E : k=0 := Fin.ext (by omega)
      rw [E]
      exact vanishing_to_nonzero_scale_ratio (fun t=>P t j) (fun t=>u t 1) w _ vNZ w0 (loose.2 j) (P_L j)
  have room := primary_weights_leave_cross_rate_room (fun t=>α t 0) (fun t=>α t 1)
    (fun t=>h t 0) (fun t=>h t 1) s w (fun t=>u t 0) (fun t=>u t 1) p q0 vp qneg
    (fun t=>α0 t 0) (fun t=>α0 t 1) w0 (fun t=>u0 t 0) (fun t=>u0 t 1) (rat 0) (rat 1)
    (sr 0) (sr 1) (oh 0) (oh 1) αtwo ⟨0,fun t _=>oldTest t⟩
  have buffer := second_balance_buffer_from_anchor_rates (fun t=>α t 0) (fun t=>α t 1)
    (fun t=>h t 0) (fun t=>h t 1) (fun t=>H t 0) (fun t=>H t 1)
    w (fun t=>u t 0) (fun t=>u t 1) p q0 vp qneg αtwo
    (fun t=>le_of_lt (α0 t 0)) (fun t=>le_of_lt (α0 t 1)) w0 (fun t=>u0 t 0) (fun t=>u0 t 1)
    (rat 0) (rat 1) (oh 0) (nh 0) (oh 1) (nh 1) ⟨0,fun t _=>oldTest t⟩
  obtain ⟨d,dp,dL,dG⟩ := second_difference_has_normalizer (fun t=>H t 0) (fun t=>H t 1)
    (fun t=>g t 0) (fun t=>g t 1) (fun t=>u t 0) (fun t=>u t 1) p q0 vp qneg
    (fun t=>u0 t 0) (fun t=>u0 t 1) (nh 0) (nh 1) (ng 0) (ng 1)
  have cm : -(c*q1)<0 := by have H:=AwgnFieldToolkit.mul_pos cp qp;dsimp [q1];grind only
  obtain ⟨rl,xl,J,HJ⟩ := stable_two_reference_second_balance (fun t=>α t 0) (fun t=>α t 1)
    (fun t=>H t 0) (fun t=>H t 1) Hb (fun t=>g t 0) (fun t=>g t 1) Gb w uB d 1 (-(c*q1)) q1
    w0 uB0 dp (by grind only) cm qp αtwo dL dG e_m g_m hb gb buffer
  let D := fun t=>H t 0-H t 1
  let ℓ := fun t=>(g t 0-g t 1)/D t
  let r := fun t=> -(α t 0*g t 0+α t 1*g t 1-ℓ t*(α t 0*H t 0+α t 1*H t 1))/(Gb t-ℓ t*Hb t)
  let x := fun t=> -(α t 0*H t 0+α t 1*H t 1+r t*Hb t)/D t
  have xx0 := second_adjustment_is_relative_little_o w D (fun t=>α t 0) x
    (by obtain ⟨N,J⟩:=buffer;exact ⟨N,fun t nt=>(J t nt).1⟩) xl
  have xx1 := second_adjustment_is_relative_little_o w D (fun t=>α t 1) x
    (by obtain ⟨N,J⟩:=buffer;exact ⟨N,fun t nt=>(J t nt).2⟩) xl
  obtain ⟨J0,γ,θ,γp,γm,θp,rp,γa,γb,hh,gg⟩ := chosen_second_balance_tail α
    (fun t=>H t 0) (fun t=>H t 1) Hb (fun t=>g t 0) (fun t=>g t 1) Gb r x α0 xx0 xx1 J HJ
  have rL : RealConverges (fun t=>w (t+J0)*r (t+J0)/uB (t+J0)) c := by
    have hh := convergence_after_common_tail _ _ rl J0
    have eq : -(-(c*q1))/q1=c := by
      have E : -(-(c*q1))=c*q1 := by grind only
      rw [E]
      have Z : (c*q1/q1)*q1=c*q1 := AwgnFieldToolkit.div_mul_cancel (b:=q1) (by intro hz;change dot q q=0 at hz;rw [hz] at qp;grind only)
      have W : ((1:R)/q1)*q1=1 := AwgnFieldToolkit.div_mul_cancel (b:=q1) (by intro hz;change dot q q=0 at hz;rw [hz] at qp;grind only)
      have T := congrArg (fun x:R=>x*((1:R)/q1)) Z
      grind only
    rwa [eq] at hh
  refine ⟨J0,γ,θ,fun t=>r (t+J0),γp,γm,θp,rp,γa,γb,?_,?_,rL,?_⟩
  · intro t
    rw [dot_three_coordinate_mix]
    exact hh t
  · intro t
    rw [dot_three_coordinate_mix]
    exact gg t
  · intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · exact convergence_after_common_tail _ _ room.1 J0
    · have E : j=0 := Fin.ext (by omega)
      rw [E]
      exact convergence_after_common_tail _ _ room.2 J0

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
