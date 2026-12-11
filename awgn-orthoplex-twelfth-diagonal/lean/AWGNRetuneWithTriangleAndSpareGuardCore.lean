import AWGNRetuneWithTetrahedronCoverCore
import AWGNManyAtomPartialPhysicalCancel
import AWGNIndependentOrthogonalCons
import AWGNRetunedMergeInheritsActualRates

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_pos div_mul_cancel)

private def threeProbe {d : Nat} (q v w : Fin d→R) : Fin 3→Fin d→R :=
  Fin.cases (fun j=>q j+v j) (Fin.cases (fun j=>q j+w j) (fun _ : Fin 1=>fun j=>q j+ -v j+ -w j))

private theorem three_probe_components {d : Nat} (q v w : Fin d→R) (c : Fin 3→R) (j : Fin d) :
    coordinates (threeProbe q v w) c j=
      (c 0+c 1+c 2)*q j+(c 0-c 2)*v j+(c 1-c 2)*w j := by
  unfold coordinates
  rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
    AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
  change c 0*(q j+v j)+(c 1*(q j+w j)+c 2*(q j+ -v j+ -w j))=_
  grind only

private theorem three_probe_dot {d : Nat} (q v w l : Fin d→R) :
    dot l (threeProbe q v w 0)=dot l q+dot l v ∧
    dot l (threeProbe q v w 1)=dot l q+dot l w ∧
    dot l (threeProbe q v w 2)=dot l q-(dot l v)-(dot l w) := by
  have n x : dot l (fun j=> -x j)= -(dot l x) := by
    have e : (fun j=> -x j)=(fun j=>(-1:R)*x j) := by funext j;grind only
    rw [e,dot_scale_right_real];grind only
  refine ⟨?_,?_,?_⟩
  · change dot l (fun j=>q j+v j)=_
    rw [AwgnFieldProjection.dot_add_right]
  · change dot l (fun j=>q j+w j)=_
    rw [AwgnFieldProjection.dot_add_right]
  · change dot l (fun j=>q j+ -v j+ -w j)=_
    rw [AwgnFieldProjection.dot_add_right,AwgnFieldProjection.dot_add_right,n,n]
    grind only

private theorem triple_correction_compared (u x a b c : R)
    (up : 0<u) (xp : 0<x) (ap : 0<a) (bp : 0<b) (cp : 0<c) (sm : 2*x≤u) :
    0<(a+b+c)*u+(a-c)*x ∧
    (a+b+c)*u≤2*((a+b+c)*u+(a-c)*x) ∧
    (a+b+c)*u+(a-c)*x≤2*((a+b+c)*u) := by
  have A := AwgnFieldToolkit.mul_le_mul_of_nonneg_left sm (le_of_lt cp)
  have B := AwgnFieldToolkit.mul_le_mul_of_nonneg_left sm (le_of_lt ap)
  have U := mul_pos (show 0<a+b+c by grind only) up
  have J := mul_pos bp up
  have L := mul_pos ap up
  have C := mul_pos cp up
  have D := mul_pos ap xp
  have E := mul_pos cp xp
  grind only

set_option maxHeartbeats 22000000 in
theorem moving_retune_with_triangle_and_spare_guard_core {a h d : Nat}
    (E : Fin h→Fin d→R) (q v w e : Fin d→R)
    (EInd : CoordinateIndependent E)
    (VI : CoordinateIndependent (tetrahedronRetuneBasis q v w e))
    (Eq : ∀ i,dot (E i) q=0) (Ev : ∀ i,dot (E i) v=0) (Ew : ∀ i,dot (E i) w=0) (Ee : ∀ i,dot (E i) e=0)
    (A : Nat→Fin a→Fin d→R) (B : Nat→Fin 3→Fin d→R)
    (G : Nat→Fin d→R) (vg : Nat→R) (vgp : ∀ t,0<vg t)
    (α : Nat→Fin a→R) (D : Nat→Fin h→Fin a→R) (κ g u I J : Nat→R) (β : Nat→Fin 3→R)
    (κp : ∀ t,0<κ t) (gp : ∀ t,0<g t) (up : ∀ t,0<u t) (Ip : ∀ t,0<I t) (Jp : ∀ t,0<J t)
    (ap : ∀ t i,0<α t i) (bp : ∀ t i,0<β t i)
    (EL : ∀ i j,RealConverges (fun t=>coordinates (A t) (D t i) j) (E i j))
    (qL : ∀ j,RealConverges (fun t=>u t*coordinates (B t) (β t) j) (q j))
    (vL : ∀ j,RealConverges (fun t=>I t*B t 1 j) (v j))
    (wL : ∀ j,RealConverges (fun t=>J t*B t 2 j) (w j))
    (eL : ∀ j,RealConverges (fun t=>vg t*G t j) (e j))
    (c l : R) (cp : 0<c) (lp : 0<l)
    (xL : ∀ j,RealConverges (fun t=>κ t*coordinates (A t) (α t) j) (-(c*q j+l*e j)))
    (fineI : RealConverges (fun t=>I t/(u t*β t 1)) 0)
    (fineJ : RealConverges (fun t=>J t/(u t*β t 2)) 0)
    (gap : RealConverges (fun t=>g t/κ t) 0)
    (room : ∀ j i,∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (D t j i/(g t*α t i))≤C) :
    ∃ N : Nat,∃ θ : Nat→Fin a→R,∃ γ : Nat→Fin 3→R,∃ μ ν : Nat→R,
      (∀ t i,0<θ t i ∧ α (t+N) i≤2*θ t i ∧ θ t i≤2*α (t+N) i) ∧
      (∀ t,0<μ t) ∧ RealConverges (fun t=>κ (t+N)*μ t/u (t+N)) c ∧
      (∀ t i,0<γ t i ∧ μ t*β (t+N) i≤2*γ t i ∧ γ t i≤2*(μ t*β (t+N) i)) ∧
      (∀ t,0<ν t) ∧ RealConverges (fun t=>κ (t+N)*ν t/vg (t+N)) l ∧
      let X := fun t j=>coordinates (A (t+N)) (θ t) j+coordinates (B (t+N)) (γ t) j+ν t*G (t+N) j
      (∀ t i,dot (E i) (X t)=0) ∧ (∀ t,dot q (X t)=0) ∧ (∀ t,dot v (X t)=0) ∧ (∀ t,dot w (X t)=0) ∧ (∀ t,dot e (X t)=0) := by
  let C0 := fun t=>threeProbe (fun j=>u t*coordinates (B t) (β t) j) (fun j=>I t*B t 1 j) (fun j=>J t*B t 2 j)
  let C := fun t=>joinVectors (C0 t) (fun _ : Fin 1=>fun j=>vg t*G t j)
  let V0 := threeProbe q v w
  let V := joinVectors V0 (fun _ : Fin 1=>e)
  let a0 : Fin 4→R := Fin.addCases (motive:=fun _=>R) (fun _ : Fin 3=>c/3) (fun _ : Fin 1=>l)
  have Vcomp (b : Fin 4→R) j : coordinates V b j=((b 0+b 1+b 2)*q j+(b 0-b 2)*v j+(b 1-b 2)*w j)+b 3*e j := by
    rw [show V=joinVectors V0 (fun _ : Fin 1=>e) from rfl,AwgnFieldProjection.join_coordinates]
    rw [show V0=threeProbe q v w from rfl,three_probe_components,coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
    rfl
  have vi : CoordinateIndependent V := by
    intro b bz j
    let a : Fin 4→R := Fin.cases (b 0+b 1+b 2) (Fin.cases (b 0-b 2) (Fin.cases (b 1-b 2) (fun _ : Fin 1=>b 3)))
    have z k : coordinates (tetrahedronRetuneBasis q v w e) a k=0 := by
      rw [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
        AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
      change (b 0+b 1+b 2)*q k+((b 0-b 2)*v k+((b 1-b 2)*w k+b 3*e k))=0
      have h := bz k
      change coordinates V b k=0 at h
      rw [Vcomp] at h
      grind only
    have x0 : b 0+b 1+b 2=0 := VI a z 0
    have x1 : b 0-b 2=0 := VI a z 1
    have x2 : b 1-b 2=0 := VI a z 2
    have x3 : b 3=0 := VI a z 3
    have all : ∀ j : Fin 4,j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by decide
    rcases all j with rfl|rfl|rfl|rfl <;> grind only
  have EI : CoordinateIndependent (joinVectors E V) := AwgnFieldProjection.independent_orthogonal_join _ _ EInd vi
    (fun i j=>Fin.addCases (motive:=fun j=>dot (E i) (V j)=0)
      (fun k=>by
        simp only [V,joinVectors,Fin.addCases_left]
        have all : ∀ a : Fin 3,a=0 ∨ a=1 ∨ a=2 := by decide
        rcases all k with rfl|rfl|rfl
        · rw [show V0=threeProbe q v w from rfl,(three_probe_dot q v w (E i)).1,Eq,Ev,AwgnFieldToolkit.add_zero]
        · rw [show V0=threeProbe q v w from rfl,(three_probe_dot q v w (E i)).2.1,Eq,Ew,AwgnFieldToolkit.add_zero]
        · rw [show V0=threeProbe q v w from rfl,(three_probe_dot q v w (E i)).2.2,Eq,Ev,Ew];grind only)
      (fun _=>by simpa only [V,joinVectors,Fin.addCases_right] using Ee i) j)
  have VL0 i j : RealConverges (fun t=>(1:R)*C0 t i j) (V0 i j) := by
    refine Fin.cases (motive:=fun i=>RealConverges (fun t=>(1:R)*C0 t i j) (V0 i j)) ?_ ?_ i
    · simpa only [C0,V0,threeProbe,Fin.cases_zero,Lean.Grind.Semiring.one_mul] using limit_add _ _ _ _ (qL j) (vL j)
    · refine Fin.cases (motive:=fun i=>RealConverges (fun t=>(1:R)*C0 t i.succ j) (V0 i.succ j)) ?_ ?_
      · simpa only [C0,V0,threeProbe,Fin.cases_succ,Fin.cases_zero,Lean.Grind.Semiring.one_mul] using limit_add _ _ _ _ (qL j) (wL j)
      · intro i
        simpa only [C0,V0,threeProbe,Fin.cases_succ,Lean.Grind.Semiring.one_mul] using
          limit_add _ _ _ _ (limit_add _ _ _ _ (qL j) (limit_neg _ _ (vL j))) (limit_neg _ _ (wL j))
  have VL i j : RealConverges (fun t=>(1:R)*C t i j) (V i j) :=
    Fin.addCases (motive:=fun i=>RealConverges (fun t=>(1:R)*C t i j) (V i j))
      (fun i=>by simpa only [C,V,joinVectors,Fin.addCases_left] using VL0 i j)
      (fun _=>by simpa only [C,V,joinVectors,Fin.addCases_right,Lean.Grind.Semiring.one_mul] using eL j) i
  have anti : (fun j=> -(c*q j+l*e j))=(fun j=> -(coordinates V a0 j)) := by
    funext j
    rw [Vcomp]
    change -(c*q j+l*e j)= -(((c/3+c/3+c/3)*q j+(c/3-c/3)*v j+(c/3-c/3)*w j)+l*e j)
    have H := div_mul_cancel (a:=c) (show (3:R)≠0 by grind only)
    grind only
  have p0 (i : Fin 4) : 0<a0 i := Fin.addCases (m:=3) (n:=1) (motive:=fun i=>0<a0 i)
    (fun i=>by simpa only [a0,Fin.addCases_left] using (dual_positive_quantities_nonzero _ _ cp (show (0:R)<3 by grind only)).2.2.2)
    (fun _=>by simpa only [a0,Fin.addCases_right] using lp) i
  have rooms := many_atom_signed_room_refine D g κ α gp κp ap gap room
  obtain ⟨K,a',b',abox,bpos,bL,orth,_⟩ := moving_many_atom_partial_physical_cancel E V EI A C α D κ
    (fun _ _=>1) κp ap (fun _ _=>by grind only) EL VL (fun j=> -(c*q j+l*e j)) a0
    p0 anti xL (fun j i=>⟨2,by grind only,(rooms j i).2⟩)
  have small (z : Nat→R) (h : RealConverges z 0) : ∃ N,∀ t,N≤t→z t≤(1/2:R) := by
    have L : RealConverges (fun t=>(1/2:R)+ -z t) (1/2) := by
      simpa only [show (1/2:R)+ -(0:R)=1/2 by grind only] using
        limit_add _ _ _ _ (limit_const (1/2:R)) (limit_neg _ _ h)
    obtain ⟨N,h⟩ := limit_strict_positive_eventually L (show (0:R)<1/2 from
      (dual_positive_quantities_nonzero _ _ (show (0:R)<1 by grind only) (show (0:R)<2 by grind only)).2.2.2)
    exact ⟨N,fun t nt=>by have P:=h t nt;grind only⟩
  obtain ⟨N1,h1⟩ := small _ fineI
  obtain ⟨N2,h2⟩ := small _ fineJ
  let σ := fun t=>t+(N1+N2)
  let τ := fun t=>σ t+K
  have tail t : t+((N1+N2)+K)=τ t := by dsimp [τ,σ];omega
  let b₀ := fun t=>b' (σ t) 0
  let b₁ := fun t=>b' (σ t) 1
  let b₂ := fun t=>b' (σ t) 2
  let μ := fun t=>(b₀ t+b₁ t+b₂ t)*u (τ t)
  let γ := fun t i=>μ t*β (τ t) i+(if i=1 then (b₀ t-b₂ t)*I (τ t) else if i=2 then (b₁ t-b₂ t)*J (τ t) else 0)
  have pm t : 0<μ t := mul_pos (show 0<b₀ t+b₁ t+b₂ t by
    have X:=bpos (σ t) 0;have Y:=bpos (σ t) 1;have Z:=bpos (σ t) 2;dsimp [b₀,b₁,b₂];grind only) (up _)
  have mL : RealConverges (fun t=>κ (τ t)*μ t/u (τ t)) c := by
    have H (i : Fin 3) : RealConverges (fun t=>κ (τ t)*b' (σ t) (Fin.castAdd 1 i)) (c/3) := by
      have one (x : R) : x/1=x := by have H:=div_mul_cancel (a:=x) (show (1:R)≠0 by grind only);grind only
      simpa only [τ,σ,one,a0,Fin.addCases_left] using convergence_after_common_tail _ _ (bL (Fin.castAdd 1 i)) (N1+N2)
    have H0 : RealConverges (fun t=>κ (τ t)*b' (σ t) 0) (c/3) := H 0
    have H1 : RealConverges (fun t=>κ (τ t)*b' (σ t) 1) (c/3) := H 1
    have H2 : RealConverges (fun t=>κ (τ t)*b' (σ t) 2) (c/3) := H 2
    have P := limit_add _ _ _ _ (limit_add _ _ _ _ H0 H1) H2
    have eq t : κ (τ t)*μ t/u (τ t)=κ (τ t)*b' (σ t) 0+κ (τ t)*b' (σ t) 1+κ (τ t)*b' (σ t) 2 := by
      have L := div_mul_cancel (a:=κ (τ t)*μ t) (show u (τ t)≠0 by have P:=up (τ t);grind only)
      have Z := div_mul_cancel (a:=(1:R)) (show u (τ t)≠0 by have P:=up (τ t);grind only)
      have H := congrArg (fun z:R=>z*(1/u (τ t))) L
      dsimp [μ,b₀,b₁,b₂] at *
      grind only
    have frac : c/3+c/3+c/3=c := by have H:=div_mul_cancel (a:=c) (show (3:R)≠0 by grind only);grind only
    simpa only [eq,frac] using P
  have smallScale t k (Y : R) (hy : Y/(u (τ t)*β (τ t) k)≤1/2) : 2*Y≤u (τ t)*β (τ t) k := by
    have pos := mul_pos (up (τ t)) (bp (τ t) k)
    have E := div_mul_cancel (a:=Y) (show u (τ t)*β (τ t) k≠0 by grind only)
    have M := AwgnFieldToolkit.mul_le_mul_of_nonneg_right hy (le_of_lt pos)
    have N := div_mul_cancel (a:=(1:R)) (show (2:R)≠0 by grind only)
    grind only
  have gcmp t i : 0<γ t i ∧ μ t*β (τ t) i≤2*γ t i ∧ γ t i≤2*(μ t*β (τ t) i) := by
    by_cases e : i=1
    · subst i
      have hh := h1 (τ t) (by dsimp [τ,σ];omega)
      have A := triple_correction_compared _ _ _ _ _ (mul_pos (up (τ t)) (bp (τ t) 1)) (Ip (τ t))
        (bpos (σ t) 0) (bpos (σ t) 1) (bpos (σ t) 2) (smallScale t 1 _ hh)
      dsimp [γ,μ,b₀,b₁,b₂]
      exact ⟨by grind only [A.1],by grind only [A.2.1],by grind only [A.2.2]⟩
    · by_cases e' : i=2
      · subst i
        have hh := h2 (τ t) (by dsimp [τ,σ];omega)
        have A := triple_correction_compared _ _ _ _ _ (mul_pos (up (τ t)) (bp (τ t) 2)) (Jp (τ t))
          (bpos (σ t) 1) (bpos (σ t) 0) (bpos (σ t) 2) (smallScale t 2 _ hh)
        simp only [γ,e,ite_false,ite_true,μ,b₀,b₁,b₂]
        exact ⟨by grind only [A.1],by grind only [A.2.1],by grind only [A.2.2]⟩
      · have P := mul_pos (pm t) (bp (τ t) i)
        simp only [γ,e,e',ite_false,AwgnFieldToolkit.add_zero]
        grind only
  let ν := fun t=>b' (σ t) 3*vg (τ t)
  have nP t : 0<ν t := mul_pos (bpos (σ t) 3) (vgp (τ t))
  have nL : RealConverges (fun t=>κ (τ t)*ν t/vg (τ t)) l := by
    have RE t : κ (τ t)*ν t/vg (τ t)=κ (τ t)*b' (σ t) 3 := by
      have nz : vg (τ t)≠0 := by have H:=vgp (τ t);grind only
      have h := div_mul_cancel (a:=κ (τ t)*ν t) nz
      have h' := div_mul_cancel (a:=(1:R)) nz
      have g := congrArg (fun a:R=>a*(1/vg (τ t))) h
      dsimp [ν] at *
      grind only
    have ae : a0 3=l := rfl
    have div1 (x : R) : x/1=x := by have H:=div_mul_cancel (a:=x) (show (1:R)≠0 by grind only);grind only
    simpa only [RE,τ,σ,ae,div1] using convergence_after_common_tail _ _ (bL (3:Fin 4)) (N1+N2)
  have re t j : coordinates (C (τ t)) (b' (σ t)) j=coordinates (B (τ t)) (γ t) j+ν t*G (τ t) j := by
    rw [show C (τ t)=joinVectors (C0 (τ t)) (fun _ : Fin 1=>fun j=>vg (τ t)*G (τ t) j) from rfl,
      AwgnFieldProjection.join_coordinates]
    have h' : coordinates (fun _ : Fin 1=>fun j=>vg (τ t)*G (τ t) j) (fun i=>b' (σ t) (Fin.natAdd 3 i)) j=ν t*G (τ t) j := by
      rw [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
      dsimp [ν]
      grind only
    rw [h']
    suffices H : coordinates (C0 (τ t)) (fun i=>b' (σ t) (Fin.castAdd 1 i)) j=coordinates (B (τ t)) (γ t) j by rw [H]
    change coordinates (threeProbe _ _ _) _ j=_
    rw [three_probe_components]
    simp only [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
    change (b' (σ t) 0+b' (σ t) 1+b' (σ t) 2)*(u (τ t)*(β (τ t) 0*B (τ t) 0 j+
      (β (τ t) 1*B (τ t) 1 j+β (τ t) 2*B (τ t) 2 j)))+
      (b' (σ t) 0-b' (σ t) 2)*(I (τ t)*B (τ t) 1 j)+(b' (σ t) 1-b' (σ t) 2)*(J (τ t)*B (τ t) 2 j)=_
    change _=γ t 0*B (τ t) 0 j+(γ t 1*B (τ t) 1 j+γ t 2*B (τ t) 2 j)
    have h01 : (0:Fin 3)≠1 := by decide
    have h02 : (0:Fin 3)≠2 := by decide
    have h21 : (2:Fin 3)≠1 := by decide
    simp only [γ,h01,h02,h21,ite_false,ite_true,AwgnFieldToolkit.add_zero]
    unfold μ b₀ b₁ b₂
    grind only
  let X := fun t j=>coordinates (A (τ t)) (a' (σ t)) j+coordinates (B (τ t)) (γ t) j+ν t*G (τ t) j
  have O t i : dot (joinVectors E V i) (X t)=0 := by
    have f := orth (σ t) i
    have eq : (fun j=>coordinates (A (τ t)) (a' (σ t)) j+coordinates (C (τ t)) (b' (σ t)) j)=X t := by
      funext j; dsimp [X];rw [re];grind only
    simpa only [τ,eq] using f
  have zE t i : dot (E i) (X t)=0 := by simpa only [joinVectors,Fin.addCases_left] using O t (Fin.castAdd 4 i)
  have zp t : dot q (X t)=0 ∧ dot v (X t)=0 ∧ dot w (X t)=0 := by
    have p0 := O t (Fin.natAdd h (0:Fin 4))
    have p1 := O t (Fin.natAdd h (1:Fin 4))
    have p2 := O t (Fin.natAdd h (2:Fin 4))
    simp only [joinVectors,Fin.addCases_right] at p0 p1 p2
    change dot (threeProbe q v w 0) (X t)=0 at p0
    change dot (threeProbe q v w 1) (X t)=0 at p1
    change dot (threeProbe q v w 2) (X t)=0 at p2
    rw [dot_comm,(three_probe_dot q v w (X t)).1] at p0
    rw [dot_comm,(three_probe_dot q v w (X t)).2.1] at p1
    rw [dot_comm,(three_probe_dot q v w (X t)).2.2] at p2
    rw [dot_comm q,dot_comm v,dot_comm w]
    grind only
  have ze t : dot e (X t)=0 := by
    have he := O t (Fin.natAdd h (Fin.natAdd 3 (0:Fin 1)))
    simpa only [V,joinVectors,Fin.addCases_right] using he
  refine ⟨(N1+N2)+K,(fun t=>a' (σ t)),γ,μ,ν,?_,pm,?_,?_,nP,?_,?_⟩
  · intro t i;rw [tail];exact abox (σ t) i
  · simpa only [tail] using mL
  · intro t i;rw [tail];exact gcmp t i
  · simpa only [tail] using nL
  · exact ⟨fun t i=>by simpa only [tail] using zE t i,fun t=>by simpa only [tail] using (zp t).1,
      fun t=>by simpa only [tail] using (zp t).2.1,fun t=>by simpa only [tail] using (zp t).2.2,fun t=>by simpa only [tail] using ze t⟩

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
