import AWGNStableThreeReferenceBalance
import AWGNSecondReferencePhysicalLimits
import AWGNSecondPhysicalRowBudgets

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates CoordinateIndependent finSum dot dot_comm)
open AwgnFieldToolkit (mul_pos le_of_lt mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right div_mul_cancel)

set_option maxHeartbeats 2500000 in
/-- Simultaneous first-pair and second-pair corrections in the exact
three-dimensional residual frame. The two macro scales need not match. -/
theorem dual_pair_three_reference_balance
    (A B : Nat→Fin 2→Fin 3→R) (α β : Nat→Fin 2→R) (w u d e : Nat→R)
    (p q v y : Fin 3→R) (c : R)
    (α0 : ∀ t i,0<α t i) (β0 : ∀ t i,0<β t i) (w0 : ∀ t,0<w t) (u0 : ∀ t,0<u t)
    (dL : ∀ j,RealConverges (fun t=>d t*(A t 0 j-A t 1 j)) (p j))
    (eL : ∀ j,RealConverges (fun t=>e t*(B t 0 j-B t 1 j)) (q j))
    (aL : ∀ j,RealConverges (fun t=>w t*(α t 0*A t 0 j+α t 1*A t 1 j)) (v j))
    (bL : ∀ j,RealConverges (fun t=>u t*(β t 0*B t 0 j+β t 1*B t 1 j)) (y j))
    (smallA : ∀ i,∃ N,∀ t,N≤t→0≤d t/(w t*α t i) ∧ d t/(w t*α t i)≤2)
    (smallB : ∀ i,∃ N,∀ t,N≤t→0≤e t/(u t*β t i) ∧ e t/(u t*β t i)≤2)
    (hi : CoordinateIndependent (Fin.cases p (Fin.cases q (fun _ : Fin 1=>y))))
    (cp : 0<c) (vEq : ∀ j,v j= -(c*y j)) :
    ∃ J : Nat, ∃ δA δB r : Nat→R,
      RealConverges δA 0 ∧ RealConverges δB 0 ∧ RealConverges (fun t=>w (t+J)*r t/u (t+J)) c ∧
      (∀ t,0<r t) ∧
      let sA := fun t=>δA t*d (t+J)/w (t+J)
      let sB := fun t=>δB t*e (t+J)/w (t+J)
      let θ : Nat→Fin 2→R := fun t=>Fin.cases (α (t+J) 0+sA t) (fun _ : Fin 1=>α (t+J) 1-sA t)
      let γ : Nat→Fin 2→R := fun t=>Fin.cases (r t*β (t+J) 0+sB t) (fun _ : Fin 1=>r t*β (t+J) 1-sB t)
      (∀ t i,α (t+J) i/2≤θ t i ∧ θ t i≤2*α (t+J) i) ∧
      (∀ t i,r t*β (t+J) i/2≤γ t i ∧ γ t i≤2*(r t*β (t+J) i)) ∧
      (∀ t j,θ t 0*A (t+J) 0 j+θ t 1*A (t+J) 1 j+
        γ t 0*B (t+J) 0 j+γ t 1*B (t+J) 1 j=0) := by
  let N : Nat→Fin 3→Fin 3→R := fun t=>Fin.cases
    (fun j=>d t*(A t 0 j-A t 1 j)) (Fin.cases (fun j=>e t*(B t 0 j-B t 1 j))
      (fun _ j=>u t*(β t 0*B t 0 j+β t 1*B t 1 j)))
  let L : Fin 3→Fin 3→R := Fin.cases p (Fin.cases q (fun _ : Fin 1=>y))
  let target := fun t j=> -(w t*(α t 0*A t 0 j+α t 1*A t 1 j))
  let targetL := fun j=> -(v j)
  let cL : Fin 3→R := Fin.cases 0 (Fin.cases 0 (fun _ : Fin 1=>c))
  have NL i j : RealConverges (fun t=>N t i j) (L i j) :=
    Fin.cases (dL j) (fun i=>Fin.cases (eL j) (fun _=>bL j) i) i
  have TL j : RealConverges (fun t=>target t j) (targetL j) := limit_neg _ _ (aL j)
  have CL : coordinates L cL=targetL := by
    funext j
    unfold coordinates
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
      AwgnFieldProjection.finSum_zero_size]
    change (0:R)*p j+(0*q j+(c*y j+0))= -(v j)
    rw [vEq]
    grind only
  let C := movingCoefficients N target
  have cl i : RealConverges (fun t=>C t i) (cL i) := by
    rw [←coefficients_eq_of_representation L hi targetL cL CL]
    exact moving_coefficients_limit N L target targetL hi NL TL i
  obtain ⟨J,HJ⟩ := eventual_representation_of_moving_span N L hi NL
  have K := independent_gram_trivial L hi
  obtain ⟨M,MG⟩ := limit_invertibility_stable (fun t=>AwgnFieldProjection.codeGram (N t))
    (AwgnFieldProjection.codeGram L) (matrixInverse (AwgnFieldProjection.codeGram L) K)
    (fun i j=>limit_dot _ _ _ _ (NL i) (NL j)) (matrix_inverse_left _ K)
  have exactC t (j : J≤t) (m : M≤t) : coordinates (N t) (C t)=target t := by
    have ind : CoordinateIndependent (N t) := fun x hx i=>
      MG t m x ((AwgnFieldProjection.codeGram_kernel_iff (N t) x).mpr hx) i
    exact HJ t j _ (AwgnFieldProjection.basis_spans (N t) ind _)
  have cTwo : RealConverges (fun t=>C t 2) c := cl 2
  have cZero : RealConverges (fun t=>C t 0) 0 := cl 0
  have cOne : RealConverges (fun t=>C t 1) 0 := cl 1
  obtain ⟨P,HP⟩ := limit_strict_positive_eventually cTwo cp
  have closeA i : ∃ K,∀ t,K≤t→ -(1/2:R)≤C t 0*(d t/(w t*α t i)) ∧
      C t 0*(d t/(w t*α t i))≤1/2 := by
    have L := vanishing_times_eventually_bounded_nonnegative _ _ 2 (by grind only) cZero (smallA i)
    obtain ⟨N,H⟩ := L (1/2) (by grind only)
    exact ⟨N,fun t nt=>by have W:=H t nt;grind only⟩
  have closeB i : ∃ K,∀ t,K≤t→ -(c/4)≤C t 1*(e t/(u t*β t i)) ∧
      C t 1*(e t/(u t*β t i))≤c/4 := by
    have hp : 0<c/4 := by
      have H := mul_pos cp (inverse_positive_of_positive (4:R) (by grind only))
      grind only
    have L := vanishing_times_eventually_bounded_nonnegative _ _ 2 (by grind only) cOne (smallB i)
    obtain ⟨N,H⟩ := L (c/4) hp
    exact ⟨N,fun t nt=>by have W:=H t nt;grind only⟩
  obtain ⟨NA,NH⟩ := general_finite_common_tail _ closeA
  obtain ⟨NB,BH⟩ := general_finite_common_tail _ closeB
  have hp : 0<c/2 := by
    have H := mul_pos cp (inverse_positive_of_positive (2:R) (by grind only))
    grind only
  obtain ⟨NC,CH⟩ := cTwo (c/2) hp
  let T := J+M+P+NA+NB+NC
  let τ := fun t=>t+T
  let δ := fun t=>C (τ t) 0
  let ε := fun t=>C (τ t) 1
  let r := fun t=>C (τ t) 2*u (τ t)/w (τ t)
  have rp t : 0<r t := by
    have R := mul_pos (mul_pos (HP (τ t) (by dsimp [τ,T];omega)) (u0 (τ t)))
      (inverse_positive_of_positive _ (w0 (τ t)))
    dsimp [r]
    grind only
  have rL : RealConverges (fun t=>w (τ t)*r t/u (τ t)) c := by
    have H := convergence_after_common_tail _ _ cTwo T
    have E t : w (τ t)*r t/u (τ t)=C (τ t) 2 := by
      have rw' := div_mul_cancel (a:=C (τ t) 2*u (τ t)) (show w (τ t)≠0 by have q:=w0 (τ t);grind only)
      have D := div_mul_cancel (a:=w (τ t)*r t) (show u (τ t)≠0 by have q:=u0 (τ t);grind only)
      have U := div_mul_cancel (a:=1) (show u (τ t)≠0 by have q:=u0 (τ t);grind only)
      have V := congrArg (fun x:R=>x*(1/u (τ t))) D
      dsimp [r] at *
      grind only
    simpa only [E] using H
  refine ⟨T,δ,ε,r,convergence_after_common_tail _ _ cZero T,convergence_after_common_tail _ _ cOne T,rL,rp,?_⟩
  intro sA sB θ γ
  have sAw t : sA t*w (τ t)=δ t*d (τ t) := div_mul_cancel (by have H:=w0 (τ t);grind only)
  have sBw t : sB t*w (τ t)=ε t*e (τ t) := div_mul_cancel (by have H:=w0 (τ t);grind only)
  have rw' t : r t*w (τ t)=C (τ t) 2*u (τ t) := div_mul_cancel (by have H:=w0 (τ t);grind only)
  have Aroom t i : -(α (τ t) i/2)≤sA t ∧ sA t≤α (τ t) i/2 := by
    have H := NH (τ t) (by dsimp [τ,T];omega) i
    have P := mul_pos (w0 (τ t)) (α0 (τ t) i)
    have D := div_mul_cancel (a:=d (τ t)) (show w (τ t)*α (τ t) i≠0 by grind only)
    have Q := congrArg (fun z:R=>C (τ t) 0*z) D
    have L := mul_le_mul_of_nonneg_right H.1 (le_of_lt P)
    have U := mul_le_mul_of_nonneg_right H.2 (le_of_lt P)
    have aa := sAw t
    constructor <;> apply positive_scale_le_cancel (w0 (τ t)) <;> dsimp [δ] at aa <;> grind only
  have Broom t i : -(r t*β (τ t) i/2)≤sB t ∧ sB t≤r t*β (τ t) i/2 := by
    have H := BH (τ t) (by dsimp [τ,T];omega) i
    have hC := (CH (τ t) (by dsimp [τ,T];omega)).2
    have P := mul_pos (u0 (τ t)) (β0 (τ t) i)
    have A := div_mul_cancel (a:=e (τ t)) (show u (τ t)*β (τ t) i≠0 by grind only)
    have D := congrArg (fun z:R=>C (τ t) 1*z) A
    have L := mul_le_mul_of_nonneg_right H.1 (le_of_lt P)
    have U := mul_le_mul_of_nonneg_right H.2 (le_of_lt P)
    have hhalf (c C : R) (H : c/2≤C) : c/4≤C/2 := by
      have J := div_mul_cancel (a:=c) (b:=4) (by grind only)
      have U := div_mul_cancel (a:=c) (b:=2) (by grind only)
      have V := div_mul_cancel (a:=C) (b:=2) (by grind only)
      have W : (c/4)*2=c/2 := by grind only
      apply positive_scale_le_cancel (show (0:R)<2 by grind only)
      grind only
    have Hsmall := hhalf c (C (τ t) 2) (by grind only)
    have G := mul_le_mul_of_nonneg_right Hsmall (le_of_lt P)
    have halfProd (u v : R) : (u/2)*v=(u*v)/2 := by
      have J := div_mul_cancel (a:=u) (b:=2) (by grind only)
      have Q := div_mul_cancel (a:=u*v) (b:=2) (by grind only)
      have H := congrArg (fun x:R=>x*v) J
      grind only
    have wHalf := halfProd (r t*β (τ t) i) (w (τ t))
    have CHalf := halfProd (C (τ t) 2) (u (τ t)*β (τ t) i)
    have BB := sBw t
    have RR := rw' t
    constructor <;> apply positive_scale_le_cancel (w0 (τ t)) <;> dsimp [ε] at BB <;> grind only
  have th t i : α (τ t) i/2≤θ t i ∧ θ t i≤2*α (τ t) i := by
    refine Fin.cases ?_ (fun i=>?_) i
    · have H := Aroom t 0
      have P := α0 (τ t) 0
      change α (τ t) 0/2≤α (τ t) 0+sA t ∧ α (τ t) 0+sA t≤2*α (τ t) 0
      grind only
    · have E : i.succ=(1:Fin 2) := Fin.ext (by change i.val+1=1;have H:=i.isLt;omega)
      rw [E]
      have H := Aroom t 1
      have P := α0 (τ t) 1
      change α (τ t) 1/2≤α (τ t) 1-sA t ∧ α (τ t) 1-sA t≤2*α (τ t) 1
      grind only
  have ga t i : r t*β (τ t) i/2≤γ t i ∧ γ t i≤2*(r t*β (τ t) i) := by
    refine Fin.cases ?_ (fun i=>?_) i
    · have H := Broom t 0
      have P := mul_pos (rp t) (β0 (τ t) 0)
      change r t*β (τ t) 0/2≤r t*β (τ t) 0+sB t ∧ r t*β (τ t) 0+sB t≤2*(r t*β (τ t) 0)
      grind only
    · have E : i.succ=(1:Fin 2) := Fin.ext (by change i.val+1=1;have H:=i.isLt;omega)
      rw [E]
      have H := Broom t 1
      have P := mul_pos (rp t) (β0 (τ t) 1)
      change r t*β (τ t) 1/2≤r t*β (τ t) 1-sB t ∧ r t*β (τ t) 1-sB t≤2*(r t*β (τ t) 1)
      grind only
  refine ⟨th,ga,fun t j=>?_⟩
  have H := congrFun (exactC (τ t) (by dsimp [τ,T];omega) (by dsimp [τ,T];omega)) j
  unfold coordinates at H
  rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
    AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at H
  change C (τ t) 0*(d (τ t)*(A (τ t) 0 j-A (τ t) 1 j))+
    (C (τ t) 1*(e (τ t)*(B (τ t) 0 j-B (τ t) 1 j))+
      C (τ t) 2*(u (τ t)*(β (τ t) 0*B (τ t) 0 j+β (τ t) 1*B (τ t) 1 j)))=
      -(w (τ t)*(α (τ t) 0*A (τ t) 0 j+α (τ t) 1*A (τ t) 1 j)) at H
  have Ax := sAw t
  have Bx := sBw t
  have Rx := rw' t
  dsimp only [δ,ε] at Ax Bx
  have Eq : (θ t 0*A (τ t) 0 j+θ t 1*A (τ t) 1 j+γ t 0*B (τ t) 0 j+γ t 1*B (τ t) 1 j)*w (τ t)=0 := by
    change ((α (τ t) 0+sA t)*A (τ t) 0 j+(α (τ t) 1-sA t)*A (τ t) 1 j+
      (r t*β (τ t) 0+sB t)*B (τ t) 0 j+(r t*β (τ t) 1-sB t)*B (τ t) 1 j)*w (τ t)=0
    grind only
  apply AwgnFieldToolkit.le_antisymm <;> apply positive_scale_le_cancel (w0 (τ t)) <;> grind only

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
