import AWGNRetuneWithPairedGuardCoverCore

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_pos mul_nonneg div_mul_cancel)

def pairedProbe {d : Nat} (q v : Fin d→R) : Fin 2→Fin d→R :=
  Fin.cases (fun j=>q j+v j) (fun _=>fun j=>q j+ -v j)

theorem family_guarded_dual_probe_independent {h b d : Nat} (E : Fin h→Fin d→R) (q v : Fin d→R) (G : Fin b→Fin d→R)
    (ind : CoordinateIndependent (joinVectors E (joinVectors (Fin.cases q (fun _ : Fin 1=>v)) G))) :
    CoordinateIndependent (joinVectors E (joinVectors (pairedProbe q v) G)) := by
  intro w hw
  let u j := w (Fin.natAdd h (Fin.castAdd b j))
  let c : Fin (h+(2+b))→R := Fin.addCases (fun j=>w (Fin.castAdd (2+b) j))
    (Fin.addCases (Fin.cases (u 0+u 1) (fun _ : Fin 1=>u 0-u 1)) (fun i=>w (Fin.natAdd h (Fin.natAdd 2 i))))
  have c0 j : coordinates (joinVectors E (joinVectors (Fin.cases q (fun _ : Fin 1=>v)) G)) c j=0 := by
    have H : coordinates (joinVectors E (joinVectors (pairedProbe q v) G)) w j=0 := hw j
    rw [AwgnFieldProjection.join_coordinates,AwgnFieldProjection.join_coordinates,awgn_coordinates_two] at H ⊢
    simp only [c,Fin.addCases_left,Fin.addCases_right]
    change coordinates E (fun i=>w (Fin.castAdd (2+b) i)) j+
      ((u 0+u 1)*q j+(u 0-u 1)*v j+coordinates G (fun i=>w (Fin.natAdd h (Fin.natAdd 2 i))) j)=0
    change coordinates E (fun i=>w (Fin.castAdd (2+b) i)) j+
      (u 0*(q j+v j)+u 1*(q j+ -v j)+coordinates G (fun i=>w (Fin.natAdd h (Fin.natAdd 2 i))) j)=0 at H
    grind only
  have z := ind c c0
  have x : u 0+u 1=0 := by simpa only [c,Fin.addCases_left,Fin.addCases_right,Fin.cases_zero] using z (Fin.natAdd h (Fin.castAdd b (0:Fin 2)))
  have y : u 0-u 1=0 := by
    simpa only [c,Fin.addCases_left,Fin.addCases_right,show (1:Fin 2)=(0:Fin 1).succ from rfl,Fin.cases_succ] using z (Fin.natAdd h (Fin.castAdd b (1:Fin 2)))
  have u0 : u 0=0 := by grind only
  have u1 : u 1=0 := by grind only
  intro i
  refine Fin.addCases (motive:=fun i=>w i=0) ?_ ?_ i
  · intro i;simpa only [c,Fin.addCases_left] using z (Fin.castAdd (2+b) i)
  · intro i
    refine Fin.addCases (motive:=fun i=>w (Fin.natAdd h i)=0) ?_ ?_ i
    · intro i
      exact Fin.cases (motive:=fun i=>u i=0) u0 (fun k=>by rw [Subsingleton.elim k 0];exact u1) i
    · intro i;simpa only [c,Fin.addCases_right] using z (Fin.natAdd h (Fin.natAdd 2 i))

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
theorem moving_retune_with_paired_guard_family_core {a h b d : Nat}
    (E : Fin h→Fin d→R) (q v : Fin d→R) (e : Fin b→Fin d→R)
    (EInd : CoordinateIndependent (joinVectors E (joinVectors (Fin.cases q (fun _ : Fin 1=>v)) e)))
    (A : Nat→Fin a→Fin d→R) (B : Nat→Fin 2→Fin d→R)
    (G : Nat→Fin b→Fin d→R) (vg : Nat→Fin b→R) (vgp : ∀ t k,0<vg t k)
    (α : Nat→Fin a→R) (D : Nat→Fin h→Fin a→R) (κ g u I : Nat→R) (β : Nat→Fin 2→R)
    (κp : ∀ t,0<κ t) (gp : ∀ t,0<g t) (up : ∀ t,0<u t) (Ip : ∀ t,0<I t)
    (ap : ∀ t i,0<α t i) (bp : ∀ t i,0<β t i)
    (EL : ∀ i j,RealConverges (fun t=>coordinates (A t) (D t i) j) (E i j))
    (qL : ∀ j,RealConverges (fun t=>u t*coordinates (B t) (β t) j) (q j))
    (vL : ∀ j,RealConverges (fun t=>I t*B t 1 j) (v j))
    (eL : ∀ k j,RealConverges (fun t=>vg t k*G t k j) (e k j))
    (c : R) (l : Fin b→R) (cp : 0<c) (lp : ∀ k,0<l k)
    (xL : ∀ j,RealConverges (fun t=>κ t*coordinates (A t) (α t) j) (-(c*q j+coordinates e l j)))
    (fine : RealConverges (fun t=>I t/(u t*β t 1)) 0)
    (gap : RealConverges (fun t=>g t/κ t) 0)
    (room : ∀ j i,∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (D t j i/(g t*α t i))≤C) :
    ∃ J : Nat,∃ θ : Nat→Fin a→R,∃ γ : Nat→Fin 2→R,∃ μ : Nat→R,∃ ν : Nat→Fin b→R,
      (∀ t i,0<θ t i ∧ α (t+J) i≤2*θ t i ∧ θ t i≤2*α (t+J) i) ∧
      (∀ t,0<μ t) ∧ RealConverges (fun t=>κ (t+J)*μ t/u (t+J)) c ∧
      (∀ t i,0<γ t i ∧ μ t*β (t+J) i≤2*γ t i ∧ γ t i≤2*(μ t*β (t+J) i)) ∧
      (∀ t k,0<ν t k) ∧ (∀ k,RealConverges (fun t=>κ (t+J)*ν t k/vg (t+J) k) (l k)) ∧
      let X := fun t j=>coordinates (A (t+J)) (θ t) j+coordinates (B (t+J)) (γ t) j+coordinates (G (t+J)) (ν t) j
      (∀ t i,dot (E i) (X t)=0) ∧ (∀ t,dot q (X t)=0) ∧ (∀ t,dot v (X t)=0) ∧ (∀ t k,dot (e k) (X t)=0) ∧
      ∀ j,RealConverges (fun t=>κ (t+J)*X t j) 0 := by
  let C := fun t=>joinVectors (pairedProbe (fun j=>u t*coordinates (B t) (β t) j) (fun j=>I t*B t 1 j))
    (fun k j=>vg t k*G t k j)
  let V := joinVectors (pairedProbe q v) e
  let a0 : Fin (2+b)→R := Fin.addCases (fun _ : Fin 2=>c/2) l
  have hp : 0<c/2 := (dual_positive_quantities_nonzero _ _ cp (show (0:R)<2 by grind only)).2.2.2
  have ap0 i : 0<a0 i := Fin.addCases (motive:=fun i=>0<a0 i)
    (fun i=>by simpa only [a0,Fin.addCases_left] using hp)
    (fun i=>by simpa only [a0,Fin.addCases_right] using lp i) i
  have EI := family_guarded_dual_probe_independent E q v e EInd
  have VL i j : RealConverges (fun t=>(1:R)*C t i j) (V i j) := by
    refine Fin.addCases (motive:=fun i=>RealConverges (fun t=>(1:R)*C t i j) (V i j)) ?_ ?_ i
    · intro i
      refine Fin.cases (motive:=fun i=>RealConverges (fun t=>(1:R)*C t (Fin.castAdd b i) j) (V (Fin.castAdd b i) j)) ?_ ?_ i
      · simpa only [C,V,joinVectors,Fin.addCases_left,pairedProbe,Fin.cases_zero,Lean.Grind.Semiring.one_mul] using limit_add _ _ _ _ (qL j) (vL j)
      · intro i
        simpa only [C,V,joinVectors,Fin.addCases_left,pairedProbe,Fin.cases_succ,Lean.Grind.Semiring.one_mul] using limit_add _ _ _ _ (qL j) (limit_neg _ _ (vL j))
    · intro i
      simpa only [C,V,joinVectors,Fin.addCases_right,Lean.Grind.Semiring.one_mul] using eL i j
  have anti : (fun j=> -(c*q j+coordinates e l j))=(fun j=> -(coordinates V a0 j)) := by
    funext j
    rw [show V=joinVectors (pairedProbe q v) e from rfl,AwgnFieldProjection.join_coordinates,awgn_coordinates_two]
    change -(c*q j+coordinates e l j)= -((c/2)*(q j+v j)+(c/2)*(q j+ -v j)+coordinates e (fun k=>a0 (Fin.natAdd 2 k)) j)
    simp only [a0,Fin.addCases_right]
    have H := div_mul_cancel (a:=c) (show (2:R)≠0 by grind only)
    grind only
  have rooms := many_atom_signed_room_refine D g κ α gp κp ap gap room
  obtain ⟨J,a',b',abox,bpos,bL,orth,van⟩ := moving_many_atom_partial_physical_cancel E V EI A C α D κ
    (fun _ _=>1) κp ap (fun _ _=>by grind only) EL VL (fun j=> -(c*q j+coordinates e l j)) a0
    ap0 anti xL (fun j i=>⟨2,by grind only,(rooms j i).2⟩)
  have smallL : RealConverges (fun t=>(1/2:R)+ -(I t/(u t*β t 1))) (1/2) := by
    simpa only [show (1/2:R)+ -(0:R)=1/2 by grind only] using
      limit_add _ _ _ _ (limit_const (1/2:R)) (limit_neg _ _ fine)
  obtain ⟨N,hN⟩ := limit_strict_positive_eventually smallL (show (0:R)<1/2 from
    (dual_positive_quantities_nonzero _ _ (show (0:R)<1 by grind only) (show (0:R)<2 by grind only)).2.2.2)
  let σ := fun t=>t+N
  let τ := fun t=>σ t+J
  have tail t : t+(N+J)=τ t := by dsimp [τ,σ];omega
  let b₀ := fun t=>b' (σ t) (Fin.castAdd b (0:Fin 2))
  let b₁ := fun t=>b' (σ t) (Fin.castAdd b (1:Fin 2))
  let μ := fun t=>(b₀ t+b₁ t)*u (τ t)
  let ν := fun t k=>b' (σ t) (Fin.natAdd 2 k)*vg (τ t) k
  have npos t k : 0<ν t k := mul_pos (bpos (σ t) (Fin.natAdd 2 k)) (vgp _ k)
  let γ := fun t i=>μ t*β (τ t) i+(if i=1 then (b₀ t-b₁ t)*I (τ t) else 0)
  have mp t : 0<μ t := mul_pos (show 0<b₀ t+b₁ t by have A:=bpos (σ t) (Fin.castAdd b (0:Fin 2));have B:=bpos (σ t) (Fin.castAdd b (1:Fin 2));dsimp [b₀,b₁];grind only) (up _)
  have mL : RealConverges (fun t=>κ (τ t)*μ t/u (τ t)) c := by
    have H i : RealConverges (fun t=>κ (τ t)*b' (σ t) i) (a0 i) := by
      have one (x : R) : x/1=x := by
        have H:=div_mul_cancel (a:=x) (show (1:R)≠0 by grind only)
        grind only
      simpa only [τ,σ,one] using convergence_after_common_tail _ _ (bL i) N
    have P := limit_add _ _ _ _ (H (Fin.castAdd b (0:Fin 2))) (H (Fin.castAdd b (1:Fin 2)))
    have Eq t : κ (τ t)*μ t/u (τ t)=κ (τ t)*b₀ t+κ (τ t)*b₁ t := by
      have H := div_mul_cancel (a:=κ (τ t)*μ t) (show u (τ t)≠0 by have P:=up (τ t);grind only)
      have Z := div_mul_cancel (a:=(1:R)) (show u (τ t)≠0 by have P:=up (τ t);grind only)
      have h := congrArg (fun z:R=>z*(1/u (τ t))) H
      dsimp [μ,b₀,b₁] at *
      grind only
    have half : c/2+c/2=c := by have H:=div_mul_cancel (a:=c) (show (2:R)≠0 by grind only);grind only
    have h : a0 (Fin.castAdd b (0:Fin 2))+a0 (Fin.castAdd b (1:Fin 2))=c := half
    simpa only [Eq,b₀,b₁,h] using P
  have gcmp t i : 0<γ t i ∧ μ t*β (τ t) i≤2*γ t i ∧ γ t i≤2*(μ t*β (τ t) i) := by
    by_cases e : i=1
    · subst i
      have H : I (τ t)/(u (τ t)*β (τ t) 1)≤1/2 := by have Z:=hN (τ t) (by dsimp [τ,σ];omega);grind only
      have z := mul_pos (up (τ t)) (bp (τ t) 1)
      have B := div_mul_cancel (a:=I (τ t)) (show u (τ t)*β (τ t) 1≠0 by grind only)
      have M := AwgnFieldToolkit.mul_le_mul_of_nonneg_right H (le_of_lt z)
      have K := div_mul_cancel (a:=(1:R)) (show (2:R)≠0 by grind only)
      have small : 2*I (τ t)≤u (τ t)*β (τ t) 1 := by grind only
      obtain ⟨P,L,U⟩ := positive_pair_compared _ _ _ _ z (Ip (τ t)) (bpos (σ t) (Fin.castAdd b (0:Fin 2))) (bpos (σ t) (Fin.castAdd b (1:Fin 2))) small
      simp only [γ,ite_true,μ]
      dsimp [b₀,b₁] at *
      exact ⟨by grind only,by grind only,by grind only⟩
    · have P := mul_pos (mp t) (bp (τ t) i)
      simp only [γ,e,ite_false,AwgnFieldToolkit.add_zero]
      grind only
  have nL k : RealConverges (fun t=>κ (τ t)*ν t k/vg (τ t) k) (l k) := by
    have eq t : κ (τ t)*ν t k/vg (τ t) k=κ (τ t)*b' (σ t) (Fin.natAdd 2 k)/(1:R) := by
      have h := div_mul_cancel (a:=κ (τ t)*ν t k) (show vg (τ t) k≠0 by have P:=vgp (τ t) k;grind only)
      have i := div_mul_cancel (a:=(1:R)) (show vg (τ t) k≠0 by have P:=vgp (τ t) k;grind only)
      have d : (κ (τ t)*ν t k/vg (τ t) k-κ (τ t)*b' (σ t) (Fin.natAdd 2 k))*vg (τ t) k=0 := by dsimp only [ν] at *;grind only
      have L := congrArg (fun x:R=>x*(1/vg (τ t) k)) d
      grind only
    simpa only [eq,τ,σ,a0,Fin.addCases_right] using convergence_after_common_tail _ _ (bL (Fin.natAdd 2 k)) N
  have re t j : coordinates (C (τ t)) (b' (σ t)) j=coordinates (B (τ t)) (γ t) j+coordinates (G (τ t)) (ν t) j := by
    unfold C
    rw [AwgnFieldProjection.join_coordinates,awgn_coordinates_two]
    have sub : coordinates (fun k j=>vg (τ t) k*G (τ t) k j) (fun k=>b' (σ t) (Fin.natAdd 2 k)) j=
        coordinates (G (τ t)) (ν t) j := by
      unfold coordinates
      apply congrArg finSum
      funext k
      dsimp [ν]
      grind only
    rw [sub,awgn_coordinates_two (B (τ t)) (γ t)]
    change b₀ t*(u (τ t)*coordinates (B (τ t)) (β (τ t)) j+(I (τ t)*B (τ t) 1 j))+
      b₁ t*(u (τ t)*coordinates (B (τ t)) (β (τ t)) j+ -(I (τ t)*B (τ t) 1 j))+coordinates (G (τ t)) (ν t) j=_
    rw [awgn_coordinates_two]
    have neq : (0:Fin 2)≠1 := by decide
    simp only [γ,neq,ite_false,ite_true,AwgnFieldToolkit.add_zero,μ]
    grind only
  let X := fun t j=>coordinates (A (τ t)) (a' (σ t)) j+coordinates (B (τ t)) (γ t) j+coordinates (G (τ t)) (ν t) j
  have eq t : (fun j=>coordinates (A (τ t)) (a' (σ t)) j+coordinates (C (τ t)) (b' (σ t)) j)=X t := by
    funext j
    dsimp [X]
    rw [re]
    grind only
  have O t i : dot (joinVectors E V i) (X t)=0 := by
    simpa only [τ,eq] using orth (σ t) i
  have zE t i : dot (E i) (X t)=0 := by
    simpa only [joinVectors,Fin.addCases_left] using O t (Fin.castAdd (2+b) i)
  have qp0 t : dot q (X t)=0 ∧ dot v (X t)=0 := by
    have p0 := O t (Fin.natAdd h (Fin.castAdd b (0:Fin 2)))
    have p1 := O t (Fin.natAdd h (Fin.castAdd b (1:Fin 2)))
    simp only [V,joinVectors,Fin.addCases_right,Fin.addCases_left] at p0 p1
    change dot (fun j=>q j+v j) (X t)=0 at p0
    change dot (fun j=>q j+ -v j) (X t)=0 at p1
    rw [dot_comm,AwgnFieldProjection.dot_add_right,dot_comm (X t) q,dot_comm (X t) v] at p0
    rw [show (fun j=>q j+ -v j)=(fun j=>q j+(-1:R)*v j) from funext (fun _=>by grind only),
      dot_comm,AwgnFieldProjection.dot_add_right,dot_scale_right_real,dot_comm (X t) q,dot_comm (X t) v] at p1
    exact ⟨by grind only,by grind only⟩
  have zG t k : dot (e k) (X t)=0 := by
    simpa only [V,joinVectors,Fin.addCases_right] using O t (Fin.natAdd h (Fin.natAdd 2 k))
  have small j : RealConverges (fun t=>κ (τ t)*X t j) 0 := by
    have L := convergence_after_common_tail _ _ (van j) N
    have T : (fun t=>κ (τ t)*(coordinates (A (τ t)) (a' (σ t)) j+
      coordinates (C (τ t)) (b' (σ t)) j))=(fun t=>κ (τ t)*X t j) := by
      funext t
      exact congrArg (fun y:R=>κ (τ t)*y) (congrFun (eq t) j)
    rw [←T]
    exact L
  refine ⟨N+J,(fun t=>a' (σ t)),γ,μ,ν,?_,mp,?_,?_,npos,?_,?_⟩
  · intro t i;rw [tail];exact abox (σ t) i
  · simpa only [tail] using mL
  · intro t i;rw [tail];exact gcmp t i
  · intro k;simpa only [tail] using nL k
  · refine ⟨?_,?_,?_,?_,?_⟩
    · intro t i;simpa only [tail] using zE t i
    · intro t;simpa only [tail] using (qp0 t).1
    · intro t;simpa only [tail] using (qp0 t).2
    · intro t k;simpa only [tail] using zG t k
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
