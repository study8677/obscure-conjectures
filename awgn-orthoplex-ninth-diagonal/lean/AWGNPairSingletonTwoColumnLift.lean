import AWGNDualPairThreeReferenceBalance
import AWGNMovingFrameNormalization
import AWGNDualSimplexSquareSolve

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_pos mul_le_mul_of_nonneg_right div_mul_cancel)

private theorem cancel_ratio (w z r C : R) (zp : 0<z) (H : r*w=C*z) : w*r/z=C := by
  have Z := div_mul_cancel (a:=w*r) (show z≠0 by grind only)
  have I := div_mul_cancel (a:=1) (show z≠0 by grind only)
  have K := congrArg (fun a:R=>a*(1/z)) Z
  grind only

private theorem cancel_zero (w x : R) (wp : 0<w) (H : w*x=0) : x=0 := by
  have I := div_mul_cancel (a:=1) (show w≠0 by grind only)
  have K := congrArg (fun a:R=>a*(1/w)) H
  grind only

set_option maxHeartbeats 2600000 in
/-- Exact cancellation on two fixed probes with vanishing full residual at the first blending rate. -/
theorem antipodal_two_column_balance_full_rate {d : Nat}
    (A : Nat→Fin 2→Fin d→R) (B : Nat→Fin d→R)
    (α : Nat→Fin 2→R) (w z δ : Nat→R)
    (ap : ∀ t i,0<α t i) (am : ∀ t,finSum (α t)=1)
    (wp : ∀ t,0<w t) (zp : ∀ t,0<z t)
    (e y : Fin d→R) (c : R)
    (ep : 0<dot e e) (yp : 0<dot y y) (ey : dot e y=0) (cp : 0<c)
    (dL : ∀ j,RealConverges (fun t=>δ t*(A t 0 j-A t 1 j)) (e j))
    (yL : ∀ j,RealConverges (fun t=>z t*B t j) (y j))
    (xL : ∀ j,RealConverges (fun t=>w t*coordinates (A t) (α t) j) (-(c*y j)))
    (room : ∀ i,∃ N,∀ t,N≤t→0≤δ t/(w t*α t i) ∧ δ t/(w t*α t i)≤2) :
    ∃ J : Nat,∃ θ : Nat→Fin 2→R,∃ r : Nat→R,
      (∀ t,0<r t) ∧ RealConverges (fun t=>w (t+J)*r t/z (t+J)) c ∧
      (∀ t,finSum (θ t)=1) ∧
      (∀ t i,0<θ t i ∧ α (t+J) i/2≤θ t i ∧ θ t i≤2*α (t+J) i) ∧
      let Y := fun t j=>coordinates (A (t+J)) (θ t) j+r t*B (t+J) j
      (∀ t,dot e (Y t)=0 ∧ dot y (Y t)=0) ∧ ∀ j,RealConverges (fun t=>w (t+J)*Y t j) 0 := by
  let E : Fin 2→Fin d→R := Fin.cases e (fun _ : Fin 1=>y)
  let T := fun v i=>dot (E i) v
  let D := fun t j=>δ t*(A t 0 j-A t 1 j)
  let B' := fun t j=>z t*B t j
  let X := fun t j=>w t*coordinates (A t) (α t) j
  let N : Nat→Fin 2→Fin 2→R := fun t=>Fin.cases (T (D t)) (fun _ : Fin 1=>T (B' t))
  let N0 : Fin 2→Fin 2→R := Fin.cases (T e) (fun _ : Fin 1=>T y)
  let a : Fin 2→R := Fin.cases 0 (fun _ : Fin 1=>c)
  have scl (q : R) (v : Fin d→R) i : T (fun j=>q*v j) i=q*T v i := by
    dsimp [T];rw [dot_scale_right_real]
  have add (v u : Fin d→R) i : T (fun j=>v j+u j) i=T v i+T u i := by
    dsimp [T];rw [AwgnFieldProjection.dot_add_right]
  have NL i j : RealConverges (fun t=>N t i j) (N0 i j) :=
    Fin.cases (limit_dot _ _ _ _ (fun _=>limit_const _) dL) (fun _=>limit_dot _ _ _ _ (fun _=>limit_const _) yL) i
  have XL j : RealConverges (fun t=> -(T (X t) j)) (c*T y j) := by
    have H := limit_dot (fun _=>E j) X (E j) (fun j=> -(c*y j)) (fun _=>limit_const _) xL
    have F : (fun j=> -(c*y j))=(fun j=>(-c)*y j) := by funext j;grind only
    change RealConverges (fun t=>T (X t) j) (T (fun j=> -(c*y j)) j) at H
    rw [F,scl] at H
    have K := limit_neg _ _ H
    have C : -((-c)*T y j)=c*T y j := by grind only
    rwa [C] at K
  have ind : CoordinateIndependent N0 := by
    intro b H i
    have Z0:=H 0;have Z1:=H 1
    change b 0*dot e e+(b 1*dot e y+0)=0 at Z0
    change b 0*dot y e+(b 1*dot y y+0)=0 at Z1
    rw [ey] at Z0
    rw [dot_comm y e,ey] at Z1
    have ep' := div_mul_cancel (a:=1) (show dot e e≠0 by grind only)
    have yp' := div_mul_cancel (a:=1) (show dot y y≠0 by grind only)
    have P := congrArg (fun v:R=>v*(1/dot e e)) Z0
    have Q := congrArg (fun v:R=>v*(1/dot y y)) Z1
    refine Fin.cases (show b 0=0 by grind only) (fun j=>?_) i
    have J : j.succ=(1:Fin 2) := Fin.ext (by have h:=j.isLt; change j.val+1=1;omega)
    rw [J];grind only
  have rep : coordinates N0 a=(fun j=>c*T y j) := by
    funext j
    unfold coordinates
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size]
    change (0:R)*T e j+(c*T y j+0)=_
    grind only
  obtain ⟨J,C,CL,Ceq⟩ := moving_square_basis_exact_tail N N0 (fun t j=> -(T (X t) j)) _ a ind NL XL rep
  have CL0 : RealConverges (fun t=>C t 0) 0 := CL 0
  have CL1 : RealConverges (fun t=>C t 1) c := CL 1
  obtain ⟨P,HP⟩ := limit_strict_positive_eventually CL1 cp
  have close i : ∃ K,∀ t,K≤t→ -(1/2:R)≤C t 0*(δ (t+J)/(w (t+J)*α (t+J) i)) ∧
      C t 0*(δ (t+J)/(w (t+J)*α (t+J) i))≤1/2 := by
    obtain ⟨M,HM⟩ := room i
    have H : ∃ N,∀ t,N≤t→0≤δ (t+J)/(w (t+J)*α (t+J) i) ∧ δ (t+J)/(w (t+J)*α (t+J) i)≤2 :=
      ⟨M,fun t h=>HM _ (by omega)⟩
    have L := vanishing_times_eventually_bounded_nonnegative _ _ 2 (by grind only) CL0 H
    obtain ⟨K,HK⟩ := L (1/2) (by grind only)
    exact ⟨K,fun t h=>by have G:=HK t h;grind only⟩
  obtain ⟨M,HM⟩ := general_finite_common_tail _ close
  let r := fun t=>C (t+(P+M)) 1*z (t+((P+M)+J))/w (t+((P+M)+J))
  let τ := fun t=>t+((P+M)+J)
  let C0 := fun t=>C (t+(P+M)) 0
  let C1 := fun t=>C (t+(P+M)) 1
  have τeq t : τ t=(t+(P+M))+J := by dsimp [τ];omega
  let h := fun t=>C0 t*δ (τ t)/w (τ t)
  let θ : Nat→Fin 2→R := fun t=>Fin.cases (α (τ t) 0+h t) (fun _ : Fin 1=>α (τ t) 1-h t)
  have hw t : h t*w (τ t)=C0 t*δ (τ t) := div_mul_cancel (by have H:=wp (τ t);grind only)
  have rw' t : r t*w (τ t)=C1 t*z (τ t) := div_mul_cancel (by have H:=wp (τ t);grind only)
  have rp t : 0<r t := by
    have p : 0<C1 t := HP _ (by omega)
    exact (dual_positive_quantities_nonzero _ _ (mul_pos p (zp (τ t))) (wp (τ t))).2.2.2
  have ratio : RealConverges (fun t=>w (τ t)*r t/z (τ t)) c := by
    have E t : w (τ t)*r t/z (τ t)=C1 t := cancel_ratio _ _ _ _ (zp (τ t)) (rw' t)
    simpa only [E] using convergence_after_common_tail _ _ CL1 (P+M)
  have near t i : -(α (τ t) i/2)≤h t ∧ h t≤α (τ t) i/2 := by
    have H := HM (t+(P+M)) (by omega) i
    rw [←τeq] at H
    have K := mul_pos (wp (τ t)) (ap (τ t) i)
    have G := div_mul_cancel (a:=δ (τ t)) (show w (τ t)*α (τ t) i≠0 by grind only)
    have Q := congrArg (fun x:R=>C0 t*x) G
    have L := mul_le_mul_of_nonneg_right H.1 (le_of_lt K)
    have U := mul_le_mul_of_nonneg_right H.2 (le_of_lt K)
    have HH := hw t
    have Eq : C (t+(P+M)) 0=C0 t := rfl
    constructor <;> apply positive_scale_le_cancel (wp (τ t)) <;> grind only
  have pos (q : R) (H : 0<q) : 0<q/2 :=
    (dual_positive_quantities_nonzero _ _ H (by grind only)).2.2.2
  have pair (V : Fin 2→Fin d→R) (b : Fin 2→R) j : coordinates V b j=b 0*V 0 j+b 1*V 1 j := by
    unfold coordinates
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,
      AwgnFieldToolkit.add_zero]
    rfl
  refine ⟨(P+M)+J,θ,r,rp,ratio,?_,?_,?_⟩
  · intro t
    have H := am (τ t)
    simp only [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at H ⊢
    change α (τ t) 0+h t+(α (τ t) 1-h t)=1
    grind only
  · intro t i
    refine Fin.cases ?_ (fun i=>?_) i
    · have H:=near t 0;have p:=pos _ (ap (τ t) 0)
      change 0<α (τ t) 0+h t ∧ α (τ t) 0/2≤α (τ t) 0+h t ∧ α (τ t) 0+h t≤2*α (τ t) 0
      grind only
    · have J : i.succ=(1:Fin 2) := Fin.ext (by have h:=i.isLt;change i.val+1=1;omega)
      rw [J]
      have H:=near t 1;have p:=pos _ (ap (τ t) 1)
      change 0<α (τ t) 1-h t ∧ α (τ t) 1/2≤α (τ t) 1-h t ∧ α (τ t) 1-h t≤2*α (τ t) 1
      grind only
  · intro Y
    have expanded t : (fun j=>w (τ t)*Y t j)=(fun j=>X (τ t) j+(C0 t*D (τ t) j+C1 t*B' (τ t) j)) := by
      funext j
      dsimp only [Y,X,D,B']
      rw [pair,pair]
      change w (τ t)*((α (τ t) 0+h t)*A (τ t) 0 j+
        (α (τ t) 1-h t)*A (τ t) 1 j+r t*B (τ t) j)=_
      have H:=hw t;have K:=rw' t
      grind only
    constructor
    · intro t
      have zero i : T (Y t) i=0 := by
        have H := congrFun (Ceq (t+(P+M))) i
        unfold coordinates at H
        rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
          AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero,←τeq] at H
        change C0 t*T (D (τ t)) i+C1 t*T (B' (τ t)) i= -(T (X (τ t)) i) at H
        apply cancel_zero _ _ (wp (τ t))
        calc
          w (τ t)*T (Y t) i=T (fun j=>w (τ t)*Y t j) i := (scl _ _ _).symm
          _ = T (fun j=>X (τ t) j+(C0 t*D (τ t) j+C1 t*B' (τ t) j)) i :=
            congrArg (fun v=>T v i) (expanded t)
          _ = T (X (τ t)) i + (C0 t*T (D (τ t)) i + C1 t*T (B' (τ t)) i) := by
            rw [add]
            congr 1
            rw [add (fun j=>C0 t*D (τ t) j) (fun j=>C1 t*B' (τ t) j) i,
              scl (C0 t) (D (τ t)) i,scl (C1 t) (B' (τ t)) i]
          _ = 0 := by rw [H];grind only
      exact ⟨zero 0,zero 1⟩
    · intro j
      have tail (f : Nat→R) (l : R) (H : RealConverges f l) :=
        convergence_after_common_tail f l H ((P+M)+J)
      have H := limit_add _ _ _ _ (tail _ _ (xL j))
        (limit_add _ _ _ _ (limit_mul _ _ _ _ (convergence_after_common_tail _ _ CL0 (P+M)) (tail _ _ (dL j)))
          (limit_mul _ _ _ _ (convergence_after_common_tail _ _ CL1 (P+M)) (tail _ _ (yL j))))
      have Z : -(c*y j)+((0:R)*e j+c*y j)=0 := by grind only
      rw [Z] at H
      have E : (fun t=>w (τ t)*Y t j)=(fun t=>X (τ t) j+(C0 t*D (τ t) j+C1 t*B' (τ t) j)) :=
        funext (fun t=>congrFun (expanded t) j)
      rw [E]
      exact H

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
