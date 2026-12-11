import AWGNManyAtomPartialPhysicalCancel
import AWGNIndependentOrthogonalCons
import AWGNRetunedMergeInheritsActualRates

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_pos mul_nonneg div_mul_cancel)

private def dualProbe {d : Nat} (q h : Fin d→R) : Fin 2→Fin d→R :=
  Fin.cases (fun j=>q j+1*h j) (fun _ : Fin 1=>fun j=>q j+(-1:R)*h j)

private theorem dual_probe_dot {d : Nat} (q h x : Fin d→R) :
    dot x (dualProbe q h 0)=dot x q+dot x h ∧
    dot x (dualProbe q h 1)=dot x q-dot x h := by
  have a : dualProbe q h 0=(fun j=>q j+1*h j) := rfl
  have b : dualProbe q h 1=(fun j=>q j+(-1:R)*h j) := rfl
  rw [a,b,AwgnFieldProjection.dot_add_right,AwgnFieldProjection.dot_add_right,dot_scale_right_real,dot_scale_right_real]
  grind only

private theorem dual_probe_independent {d : Nat} (q h : Fin d→R)
    (qp : 0<dot q q) (hp : 0<dot h h) (qh : dot q h=0) :
    CoordinateIndependent (dualProbe q h) := by
  intro w hw i
  have hq : dot h q=0 := (dot_comm _ _).trans qh
  have form (x : Fin d→R) :
      dot x (coordinates (dualProbe q h) w)=
        w 0*(dot x q+dot x h)+w 1*(dot x q-dot x h) := by
    rw [AwgnFieldProjection.dot_coordinates,AwgnFieldProjection.finSum_succ,
      AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
    have r := dual_probe_dot q h x
    rw [show (0:Fin 1).succ=1 by decide,r.1,r.2]
  have z : coordinates (dualProbe q h) w=(fun _=>0) := funext hw
  have Q := form q
  have H := form h
  rw [z,AwgnFieldProjection.dot_zero_right,qh] at Q
  rw [z,AwgnFieldProjection.dot_zero_right,hq] at H
  have I := div_mul_cancel (a:=(1:R)) (show dot q q≠0 by grind only)
  have J := div_mul_cancel (a:=(1:R)) (show dot h h≠0 by grind only)
  have U := congrArg (fun x:R=>x*(1/dot q q)) Q
  have V := congrArg (fun x:R=>x*(1/dot h h)) H
  have w0 : w 0=0 := by grind only
  have w1 : w 1=0 := by grind only
  refine Fin.cases (motive:=fun i=>w i=0) w0 ?_ i
  intro j
  have e : j=0 := Subsingleton.elim _ _
  subst j
  exact w1

private theorem positive_pair_compared (u x p q : R)
    (up : 0<u) (xp : 0<x) (pp : 0<p) (qp : 0<q)
    (x2 : 2*x≤u) :
    let b := (p+q)*u+(p-q)*x
    0<b ∧ (p+q)*u≤2*b ∧ b≤2*((p+q)*u) := by
  intro b
  have z := mul_pos (show 0<p+q by grind only) up
  have U := AwgnFieldToolkit.mul_le_mul_of_nonneg_right
    (show -(p+q)≤p-q by grind only) (le_of_lt xp)
  have V := AwgnFieldToolkit.mul_le_mul_of_nonneg_right
    (show p-q≤p+q by grind only) (le_of_lt xp)
  have H := AwgnFieldToolkit.mul_le_mul_of_nonneg_left x2 (show 0≤p+q by grind only)
  dsimp [b]
  constructor <;> grind only

set_option maxHeartbeats 14500000 in
theorem moving_retune_with_paired_cover_vanishing {a h d : Nat}
    (E : Fin h→Fin d→R) (q v : Fin d→R)
    (EInd : CoordinateIndependent E) (qp : 0<dot q q) (vp : 0<dot v v) (qv : dot q v=0)
    (Eq : ∀ i,dot (E i) q=0) (Ev : ∀ i,dot (E i) v=0)
    (A : Nat→Fin a→Fin d→R) (B : Nat→Fin 2→Fin d→R)
    (α : Nat→Fin a→R) (D : Nat→Fin h→Fin a→R) (κ g u I : Nat→R) (β : Nat→Fin 2→R)
    (κp : ∀ t,0<κ t) (gp : ∀ t,0<g t) (up : ∀ t,0<u t) (Ip : ∀ t,0<I t)
    (ap : ∀ t i,0<α t i) (bp : ∀ t i,0<β t i)
    (EL : ∀ i j,RealConverges (fun t=>coordinates (A t) (D t i) j) (E i j))
    (qL : ∀ j,RealConverges (fun t=>u t*coordinates (B t) (β t) j) (q j))
    (vL : ∀ j,RealConverges (fun t=>I t*B t 1 j) (v j))
    (c : R) (cp : 0<c)
    (xL : ∀ j,RealConverges (fun t=>κ t*coordinates (A t) (α t) j) (-(c*q j)))
    (fine : RealConverges (fun t=>I t/(u t*β t 1)) 0)
    (gap : RealConverges (fun t=>g t/κ t) 0)
    (room : ∀ j i,∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (D t j i/(g t*α t i))≤C) :
    ∃ J : Nat,∃ θ : Nat→Fin a→R,∃ γ : Nat→Fin 2→R,∃ μ : Nat→R,
      (∀ t i,0<θ t i ∧ α (t+J) i≤2*θ t i ∧ θ t i≤2*α (t+J) i) ∧
      (∀ t,0<μ t) ∧ RealConverges (fun t=>κ (t+J)*μ t/u (t+J)) c ∧
      (∀ t i,0<γ t i ∧ μ t*β (t+J) i≤2*γ t i ∧ γ t i≤2*(μ t*β (t+J) i)) ∧
      let X := fun t j=>coordinates (A (t+J)) (θ t) j+coordinates (B (t+J)) (γ t) j
      (∀ t i,dot (E i) (X t)=0) ∧ (∀ t,dot q (X t)=0) ∧ (∀ t,dot v (X t)=0) ∧
      ∀ j,RealConverges (fun t=>κ (t+J)*X t j) 0 := by
  let C := fun t=>dualProbe (fun j=>u t*coordinates (B t) (β t) j) (fun j=>I t*B t 1 j)
  let V := dualProbe q v
  have EI : CoordinateIndependent (joinVectors E V) := AwgnFieldProjection.independent_orthogonal_join E V EInd
    (dual_probe_independent q v qp vp qv) (fun i j=>
      Fin.cases (motive:=fun j=>dot (E i) (V j)=0)
        (by rw [(dual_probe_dot q v (E i)).1,Eq,Ev,AwgnFieldToolkit.add_zero])
        (fun l=>by
          have e : l=0 := Subsingleton.elim _ _
          subst l
          change dot (E i) (V 1)=0
          rw [show dot (E i) (V 1)=_ from (dual_probe_dot q v (E i)).2,Eq,Ev]
          grind only) j)
  have VL i j : RealConverges (fun t=>(1:R)*C t i j) (V i j) := by
    refine Fin.cases (motive:=fun i=>RealConverges (fun t=>(1:R)*C t i j) (V i j)) ?_ ?_ i
    · simpa only [C,V,dualProbe,Fin.cases_zero,Lean.Grind.Semiring.one_mul] using limit_add _ _ _ _ (qL j) (vL j)
    · intro i
      simpa only [C,V,dualProbe,Fin.cases_succ,Lean.Grind.Semiring.one_mul,←Lean.Grind.Ring.neg_eq_neg_one_mul] using
        limit_add _ _ _ _ (qL j) (limit_neg _ _ (vL j))
  have anti : (fun j=> -(c*q j))=(fun j=> -(coordinates V (fun _=>c/2) j)) := by
    funext j
    simp only [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero,V,dualProbe,
      Fin.cases_zero,Fin.cases_succ]
    have H := div_mul_cancel (a:=c) (show (2:R)≠0 by grind only)
    grind only
  have rooms := many_atom_signed_room_refine D g κ α gp κp ap gap room
  obtain ⟨J,a',b',abox,bpos,bL,orth,van⟩ := moving_many_atom_partial_physical_cancel E V EI A C α D κ
    (fun _ _=>1) κp ap (fun _ _=>by grind only) EL VL (fun j=> -(c*q j)) (fun _=>c/2)
    (fun _=>(dual_positive_quantities_nonzero _ _ cp (show (0:R)<2 by grind only)).2.2.2)
    anti xL (fun j i=>⟨2,by grind only,(rooms j i).2⟩)
  have smallL : RealConverges (fun t=>(1/2:R)+ -(I t/(u t*β t 1))) (1/2) := by
    simpa only [show (1/2:R)+ -(0:R)=1/2 by grind only] using
      limit_add _ _ _ _ (limit_const (1/2:R)) (limit_neg _ _ fine)
  obtain ⟨N,hN⟩ := limit_strict_positive_eventually smallL (show (0:R)<1/2 from
    (dual_positive_quantities_nonzero _ _ (show (0:R)<1 by grind only) (show (0:R)<2 by grind only)).2.2.2)
  let σ := fun t=>t+N
  let τ := fun t=>σ t+J
  have tail t : t+(N+J)=τ t := by dsimp [τ,σ];omega
  let b₀ := fun t=>b' (σ t) 0
  let b₁ := fun t=>b' (σ t) 1
  let μ := fun t=>(b₀ t+b₁ t)*u (τ t)
  let γ := fun t i=>μ t*β (τ t) i+(if i=1 then (b₀ t-b₁ t)*I (τ t) else 0)
  have mp t : 0<μ t := mul_pos (show 0<b₀ t+b₁ t by have A:=bpos (σ t) 0;have B:=bpos (σ t) 1;dsimp [b₀,b₁];grind only) (up _)
  have mL : RealConverges (fun t=>κ (τ t)*μ t/u (τ t)) c := by
    have H i : RealConverges (fun t=>κ (τ t)*b' (σ t) i) (c/2) := by
      have one (x : R) : x/1=x := by
        have H:=div_mul_cancel (a:=x) (show (1:R)≠0 by grind only)
        grind only
      simpa only [τ,σ,one] using convergence_after_common_tail _ _ (bL i) N
    have P := limit_add _ _ _ _ (H 0) (H 1)
    have Eq t : κ (τ t)*μ t/u (τ t)=κ (τ t)*b' (σ t) 0+κ (τ t)*b' (σ t) 1 := by
      have H := div_mul_cancel (a:=κ (τ t)*μ t) (show u (τ t)≠0 by have P:=up (τ t);grind only)
      have Z := div_mul_cancel (a:=(1:R)) (show u (τ t)≠0 by have P:=up (τ t);grind only)
      have h := congrArg (fun z:R=>z*(1/u (τ t))) H
      dsimp [μ,b₀,b₁] at *
      grind only
    have half : c/2+c/2=c := by have H:=div_mul_cancel (a:=c) (show (2:R)≠0 by grind only);grind only
    simpa only [Eq,half] using P
  have gcmp t i : 0<γ t i ∧ μ t*β (τ t) i≤2*γ t i ∧ γ t i≤2*(μ t*β (τ t) i) := by
    by_cases e : i=1
    · subst i
      have H : I (τ t)/(u (τ t)*β (τ t) 1)≤1/2 := by have Z:=hN (τ t) (by dsimp [τ,σ];omega);grind only
      have z := mul_pos (up (τ t)) (bp (τ t) 1)
      have B := div_mul_cancel (a:=I (τ t)) (show u (τ t)*β (τ t) 1≠0 by grind only)
      have M := AwgnFieldToolkit.mul_le_mul_of_nonneg_right H (le_of_lt z)
      have K := div_mul_cancel (a:=(1:R)) (show (2:R)≠0 by grind only)
      have small : 2*I (τ t)≤u (τ t)*β (τ t) 1 := by grind only
      obtain ⟨P,L,U⟩ := positive_pair_compared _ _ _ _ z (Ip (τ t)) (bpos (σ t) 0) (bpos (σ t) 1) small
      simp only [γ,ite_true,μ]
      dsimp [b₀,b₁] at *
      exact ⟨by grind only,by grind only,by grind only⟩
    · have P := mul_pos (mp t) (bp (τ t) i)
      simp only [γ,e,ite_false,AwgnFieldToolkit.add_zero]
      grind only
  have re t j : coordinates (C (τ t)) (b' (σ t)) j=coordinates (B (τ t)) (γ t) j := by
    simp only [C,dualProbe,coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,
      AwgnFieldToolkit.add_zero,Fin.cases_zero,Fin.cases_succ,γ]
    have e : (0:Fin 2)≠1 := by decide
    simp only [e,ite_false,AwgnFieldToolkit.add_zero]
    dsimp [μ,b₀,b₁]
    grind only
  let X := fun t j=>coordinates (A (τ t)) (a' (σ t)) j+coordinates (B (τ t)) (γ t) j
  have eq t : (fun j=>coordinates (A (τ t)) (a' (σ t)) j+coordinates (C (τ t)) (b' (σ t)) j)=X t := by
    funext j
    dsimp [X];rw [re]
  have O t i : dot (joinVectors E V i) (X t)=0 := by
    simpa only [τ,eq] using orth (σ t) i
  have small j : RealConverges (fun t=>κ (τ t)*X t j) 0 := by
    have L := convergence_after_common_tail _ _ (van j) N
    have T : (fun t=>κ (τ t)*(coordinates (A (τ t)) (a' (σ t)) j+
      coordinates (C (τ t)) (b' (σ t)) j))=(fun t=>κ (τ t)*X t j) := by
      funext t
      exact congrArg (fun y:R=>κ (τ t)*y) (congrFun (eq t) j)
    rw [←T]
    exact L
  have zE t i : dot (E i) (X t)=0 := by
    simpa only [joinVectors,Fin.addCases_left] using O t (Fin.castAdd 2 i)
  have qp0 t : dot q (X t)=0 ∧ dot v (X t)=0 := by
    have p0 := O t (Fin.natAdd h (0:Fin 2))
    have p1 := O t (Fin.natAdd h (1:Fin 2))
    simp only [joinVectors,Fin.addCases_right] at p0 p1
    have S := dual_probe_dot q v (X t)
    rw [dot_comm,show V=dualProbe q v from rfl,S.1] at p0
    rw [dot_comm,show V=dualProbe q v from rfl,S.2] at p1
    rw [dot_comm q,dot_comm v]
    grind only
  refine ⟨N+J,(fun t=>a' (σ t)),γ,μ,?_,mp,?_,?_,?_⟩
  · intro t i;rw [tail];exact abox (σ t) i
  · simpa only [tail] using mL
  · intro t i;rw [tail];exact gcmp t i
  · refine ⟨?_,?_,?_,?_⟩
    · intro t i;simpa only [tail] using zE t i
    · intro t;simpa only [tail] using (qp0 t).1
    · intro t;simpa only [tail] using (qp0 t).2
    · intro j;simpa only [tail] using small j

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
