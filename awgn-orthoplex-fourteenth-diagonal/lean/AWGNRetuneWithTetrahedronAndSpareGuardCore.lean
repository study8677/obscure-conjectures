import AWGNFiveProbeCover
import AWGNManyAtomPartialPhysicalCancel
import AWGNIndependentOrthogonalCons
import AWGNRetunedMergeInheritsActualRates

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_pos div_mul_cancel)


private def mixedTetrahedronBasis {d : Nat} (q v w z : Fin d→R) : Fin 4→Fin d→R :=
  Fin.cases q (Fin.cases v (Fin.cases w (fun _ : Fin 1=>z)))

private def fourProbe {d : Nat} (q v w z : Fin d→R) : Fin 4→Fin d→R :=
  Fin.cases (fun j=>q j+v j) (Fin.cases (fun j=>q j+w j)
    (Fin.cases (fun j=>q j+z j) (fun _ : Fin 1=>fun j=>q j+ -v j+ -w j+ -z j)))

private theorem fin_four_split (i : Fin 4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by
  have E : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 := by have h:=i.isLt;omega
  rcases E with e|e|e|e
  · exact Or.inl (Fin.ext e)
  · exact Or.inr (Or.inl (Fin.ext e))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext e)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext e)))

private theorem four_probe_components {d : Nat} (q v w z : Fin d→R) (c : Fin 4→R) (j : Fin d) :
    coordinates (fourProbe q v w z) c j=
      (c 0+c 1+c 2+c 3)*q j+(c 0-c 3)*v j+(c 1-c 3)*w j+(c 2-c 3)*z j := by
  unfold coordinates
  rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ, AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
  change c 0*(q j+v j)+(c 1*(q j+w j)+(c 2*(q j+z j)+c 3*(q j+ -v j+ -w j+ -z j)))=_
  grind only

private theorem four_probe_independent {d : Nat} (q v w z : Fin d→R)
    (IND : CoordinateIndependent (mixedTetrahedronBasis q v w z)) : CoordinateIndependent (fourProbe q v w z) := by
  intro c zero i
  let a : Fin 4→R := Fin.cases (c 0+c 1+c 2+c 3) (Fin.cases (c 0-c 3) (Fin.cases (c 1-c 3) (fun _ : Fin 1=>c 2-c 3)))
  have Z l : finSum (fun j=>a j*mixedTetrahedronBasis q v w z j l)=0 := by
    have H := zero l
    change coordinates (fourProbe q v w z) c l=0 at H
    rw [four_probe_components] at H
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ, AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
    change (c 0+c 1+c 2+c 3)*q l+((c 0-c 3)*v l+((c 1-c 3)*w l+(c 2-c 3)*z l))=0
    grind only
  have g0 : c 0+c 1+c 2+c 3=0 := IND a Z 0
  have g1 : c 0-c 3=0 := IND a Z 1
  have g2 : c 1-c 3=0 := IND a Z 2
  have g3 : c 2-c 3=0 := IND a Z 3
  rcases fin_four_split i with e|e|e|e <;> rw [e] <;> grind only

private theorem four_probe_dot {d : Nat} (q v w z l : Fin d→R) :
    dot l (fourProbe q v w z 0)=dot l q+dot l v ∧
    dot l (fourProbe q v w z 1)=dot l q+dot l w ∧
    dot l (fourProbe q v w z 2)=dot l q+dot l z ∧
    dot l (fourProbe q v w z 3)=dot l q-(dot l v)-(dot l w)-(dot l z) := by
  have n x : dot l (fun j=> -x j)= -(dot l x) := by
    have e : (fun j=> -x j)=(fun j=>(-1:R)*x j) := by funext j;grind only
    rw [e,dot_scale_right_real];grind only
  refine ⟨?_,?_,?_,?_⟩
  · change dot l (fun j=>q j+v j)=_
    rw [AwgnFieldProjection.dot_add_right]
  · change dot l (fun j=>q j+w j)=_
    rw [AwgnFieldProjection.dot_add_right]
  · change dot l (fun j=>q j+z j)=_
    rw [AwgnFieldProjection.dot_add_right]
  · change dot l (fun j=>q j+ -v j+ -w j+ -z j)=_
    rw [AwgnFieldProjection.dot_add_right,AwgnFieldProjection.dot_add_right,AwgnFieldProjection.dot_add_right,n,n,n]
    grind only

private theorem quad_correction_compared (u x a b c e : R)
    (up : 0<u) (xp : 0<x) (ap : 0<a) (bp : 0<b) (cp : 0<c) (ep : 0<e) (sm : 2*x≤u) :
    0<(a+b+c+e)*u+(a-e)*x ∧
    (a+b+c+e)*u≤2*((a+b+c+e)*u+(a-e)*x) ∧
    (a+b+c+e)*u+(a-e)*x≤2*((a+b+c+e)*u) := by
  have A := AwgnFieldToolkit.mul_le_mul_of_nonneg_left sm (le_of_lt ep)
  have B := AwgnFieldToolkit.mul_le_mul_of_nonneg_left sm (le_of_lt ap)
  have U := mul_pos (show 0<a+b+c+e by grind only) up
  have J := mul_pos bp up
  have L := mul_pos ap up
  have C := mul_pos cp up
  have Ce := mul_pos ep up
  have D := mul_pos ap xp
  have E := mul_pos ep xp
  grind only

set_option maxHeartbeats 22000000 in
theorem moving_retune_with_tetrahedron_and_spare_guard_core {a h d : Nat}
    (E : Fin h→Fin d→R) (q v w z e : Fin d→R)
    (EInd : CoordinateIndependent E)
    (VI : CoordinateIndependent (fiveProbeBasis q v w z e))
    (Eq : ∀ i,dot (E i) q=0) (Ev : ∀ i,dot (E i) v=0) (Ew : ∀ i,dot (E i) w=0) (Ez : ∀ i,dot (E i) z=0) (Ee : ∀ i,dot (E i) e=0)
    (A : Nat→Fin a→Fin d→R) (B : Nat→Fin 4→Fin d→R)
    (G : Nat→Fin d→R) (vg : Nat→R) (vgp : ∀ t,0<vg t)
    (α : Nat→Fin a→R) (D : Nat→Fin h→Fin a→R) (κ g u I J S : Nat→R) (β : Nat→Fin 4→R)
    (κp : ∀ t,0<κ t) (gp : ∀ t,0<g t) (up : ∀ t,0<u t) (Ip : ∀ t,0<I t) (Jp : ∀ t,0<J t) (Sp : ∀ t,0<S t)
    (ap : ∀ t i,0<α t i) (bp : ∀ t i,0<β t i)
    (EL : ∀ i j,RealConverges (fun t=>coordinates (A t) (D t i) j) (E i j))
    (qL : ∀ j,RealConverges (fun t=>u t*coordinates (B t) (β t) j) (q j))
    (vL : ∀ j,RealConverges (fun t=>I t*B t 1 j) (v j))
    (wL : ∀ j,RealConverges (fun t=>J t*B t 2 j) (w j))
    (zL : ∀ j,RealConverges (fun t=>S t*B t 3 j) (z j))
    (eL : ∀ j,RealConverges (fun t=>vg t*G t j) (e j))
    (c l : R) (cp : 0<c) (lp : 0<l)
    (xL : ∀ j,RealConverges (fun t=>κ t*coordinates (A t) (α t) j) (-(c*q j+l*e j)))
    (fineI : RealConverges (fun t=>I t/(u t*β t 1)) 0)
    (fineJ : RealConverges (fun t=>J t/(u t*β t 2)) 0)
    (fineS : RealConverges (fun t=>S t/(u t*β t 3)) 0)
    (gap : RealConverges (fun t=>g t/κ t) 0)
    (room : ∀ j i,∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (D t j i/(g t*α t i))≤C) :
    ∃ N : Nat,∃ θ : Nat→Fin a→R,∃ γ : Nat→Fin 4→R,∃ μ ν : Nat→R,
      (∀ t i,0<θ t i ∧ α (t+N) i≤2*θ t i ∧ θ t i≤2*α (t+N) i) ∧
      (∀ t,0<μ t) ∧ RealConverges (fun t=>κ (t+N)*μ t/u (t+N)) c ∧
      (∀ t i,0<γ t i ∧ μ t*β (t+N) i≤2*γ t i ∧ γ t i≤2*(μ t*β (t+N) i)) ∧
      (∀ t,0<ν t) ∧ RealConverges (fun t=>κ (t+N)*ν t/vg (t+N)) l ∧
      let X := fun t j=>coordinates (A (t+N)) (θ t) j+coordinates (B (t+N)) (γ t) j+ν t*G (t+N) j
      (∀ t i,dot (E i) (X t)=0) ∧ (∀ t,dot q (X t)=0) ∧ (∀ t,dot v (X t)=0) ∧ (∀ t,dot w (X t)=0) ∧ (∀ t,dot z (X t)=0) ∧ (∀ t,dot e (X t)=0) := by
  let C0 := fun t=>fourProbe (fun j=>u t*coordinates (B t) (β t) j)
    (fun j=>I t*B t 1 j) (fun j=>J t*B t 2 j) (fun j=>S t*B t 3 j)
  let C := fun t=>joinVectors (C0 t) (fun _ : Fin 1=>fun j=>vg t*G t j)
  let V0 := fourProbe q v w z
  let V := joinVectors V0 (fun _ : Fin 1=>e)
  let a0 : Fin 5→R := Fin.addCases (motive:=fun _=>R) (fun _ : Fin 4=>c/4) (fun _ : Fin 1=>l)
  have Vcomp (b : Fin 5→R) j : coordinates V b j=
      ((b 0+b 1+b 2+b 3)*q j+(b 0-b 3)*v j+(b 1-b 3)*w j+(b 2-b 3)*z j)+b 4*e j := by
    rw [show V=joinVectors V0 (fun _ : Fin 1=>e) from rfl,AwgnFieldProjection.join_coordinates]
    rw [show V0=fourProbe q v w z from rfl,four_probe_components,coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
    rfl
  have vi : CoordinateIndependent V := by
    intro b bz j
    let a : Fin 5→R := Fin.cases (b 0+b 1+b 2+b 3) (Fin.cases (b 0-b 3) (Fin.cases (b 1-b 3) (Fin.cases (b 2-b 3) (fun _ : Fin 1=>b 4))))
    have zz k : coordinates (fiveProbeBasis q v w z e) a k=0 := by
      rw [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
        AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
      change (b 0+b 1+b 2+b 3)*q k+((b 0-b 3)*v k+((b 1-b 3)*w k+((b 2-b 3)*z k+b 4*e k)))=0
      have h := bz k
      change coordinates V b k=0 at h
      rw [Vcomp] at h
      grind only
    have x0 : b 0+b 1+b 2+b 3=0 := VI a zz 0
    have x1 : b 0-b 3=0 := VI a zz 1
    have x2 : b 1-b 3=0 := VI a zz 2
    have x3 : b 2-b 3=0 := VI a zz 3
    have x4 : b 4=0 := VI a zz 4
    rcases five_probe_index_cases j with rfl|rfl|rfl|rfl|rfl <;> grind only
  have EI : CoordinateIndependent (joinVectors E V) := AwgnFieldProjection.independent_orthogonal_join _ _ EInd vi
    (fun i j=>Fin.addCases (motive:=fun j=>dot (E i) (V j)=0)
      (fun k=>by
        simp only [V,joinVectors,Fin.addCases_left]
        rcases fin_four_split k with rfl|rfl|rfl|rfl
        · rw [show V0=fourProbe q v w z from rfl,(four_probe_dot q v w z (E i)).1,Eq,Ev,AwgnFieldToolkit.add_zero]
        · rw [show V0=fourProbe q v w z from rfl,(four_probe_dot q v w z (E i)).2.1,Eq,Ew,AwgnFieldToolkit.add_zero]
        · rw [show V0=fourProbe q v w z from rfl,(four_probe_dot q v w z (E i)).2.2.1,Eq,Ez,AwgnFieldToolkit.add_zero]
        · rw [show V0=fourProbe q v w z from rfl,(four_probe_dot q v w z (E i)).2.2.2,Eq,Ev,Ew,Ez];grind only)
      (fun _=>by simpa only [V,joinVectors,Fin.addCases_right] using Ee i) j)
  have VL0 i j : RealConverges (fun t=>(1:R)*C0 t i j) (V0 i j) := by
    rcases fin_four_split i with e|e|e|e <;> subst i
    · simpa only [C0,V0,fourProbe,Fin.cases_zero,Lean.Grind.Semiring.one_mul] using limit_add _ _ _ _ (qL j) (vL j)
    · change RealConverges (fun t=>(1:R)*(u t*coordinates (B t) (β t) j+J t*B t 2 j)) (q j+w j)
      simpa only [Lean.Grind.Semiring.one_mul] using limit_add _ _ _ _ (qL j) (wL j)
    · change RealConverges (fun t=>(1:R)*(u t*coordinates (B t) (β t) j+S t*B t 3 j)) (q j+z j)
      simpa only [Lean.Grind.Semiring.one_mul] using limit_add _ _ _ _ (qL j) (zL j)
    · change RealConverges (fun t=>(1:R)*(u t*coordinates (B t) (β t) j+ -(I t*B t 1 j)+ -(J t*B t 2 j)+ -(S t*B t 3 j))) (q j+ -v j+ -w j+ -z j)
      simpa only [Lean.Grind.Semiring.one_mul] using
        limit_add _ _ _ _ (limit_add _ _ _ _ (limit_add _ _ _ _ (qL j) (limit_neg _ _ (vL j))) (limit_neg _ _ (wL j))) (limit_neg _ _ (zL j))
  have VL i j : RealConverges (fun t=>(1:R)*C t i j) (V i j) :=
    Fin.addCases (motive:=fun i=>RealConverges (fun t=>(1:R)*C t i j) (V i j))
      (fun i=>by simpa only [C,V,joinVectors,Fin.addCases_left] using VL0 i j)
      (fun _=>by simpa only [C,V,joinVectors,Fin.addCases_right,Lean.Grind.Semiring.one_mul] using eL j) i
  have anti : (fun j=> -(c*q j+l*e j))=(fun j=> -(coordinates V a0 j)) := by
    funext j
    rw [Vcomp]
    change -(c*q j+l*e j)= -(((c/4+c/4+c/4+c/4)*q j+(c/4-c/4)*v j+(c/4-c/4)*w j+(c/4-c/4)*z j)+l*e j)
    have H := div_mul_cancel (a:=c) (show (4:R)≠0 by grind only)
    grind only
  have p0 (i : Fin 5) : 0<a0 i := Fin.addCases (m:=4) (n:=1) (motive:=fun i=>0<a0 i)
    (fun i=>by simpa only [a0,Fin.addCases_left] using (dual_positive_quantities_nonzero _ _ cp (show (0:R)<4 by grind only)).2.2.2)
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
  obtain ⟨N3,h3⟩ := small _ fineS
  let σ := fun t=>t+(N1+N2+N3)
  let τ := fun t=>σ t+K
  have tail t : t+((N1+N2+N3)+K)=τ t := by dsimp [τ,σ];omega
  let b₀ := fun t=>b' (σ t) 0
  let b₁ := fun t=>b' (σ t) 1
  let b₂ := fun t=>b' (σ t) 2
  let b₃ := fun t=>b' (σ t) 3
  let μ := fun t=>(b₀ t+b₁ t+b₂ t+b₃ t)*u (τ t)
  let γ := fun t i=>μ t*β (τ t) i+(if i=1 then (b₀ t-b₃ t)*I (τ t) else if i=2 then (b₁ t-b₃ t)*J (τ t) else if i=3 then (b₂ t-b₃ t)*S (τ t) else 0)
  have pm t : 0<μ t := mul_pos (show 0<b₀ t+b₁ t+b₂ t+b₃ t by
    have X:=bpos (σ t) 0;have Y:=bpos (σ t) 1;have Z:=bpos (σ t) 2;have D:=bpos (σ t) 3
    dsimp [b₀,b₁,b₂,b₃];grind only) (up _)
  have mL : RealConverges (fun t=>κ (τ t)*μ t/u (τ t)) c := by
    have H (i : Fin 4) : RealConverges (fun t=>κ (τ t)*b' (σ t) (Fin.castAdd 1 i)) (c/4) := by
      have one (x : R) : x/1=x := by have H:=div_mul_cancel (a:=x) (show (1:R)≠0 by grind only);grind only
      simpa only [τ,σ,one,a0,Fin.addCases_left] using convergence_after_common_tail _ _ (bL (Fin.castAdd 1 i)) (N1+N2+N3)
    have P := limit_add _ _ _ _ (limit_add _ _ _ _ (limit_add _ _ _ _ (H 0) (H 1)) (H 2)) (H 3)
    have eq t : κ (τ t)*μ t/u (τ t)=κ (τ t)*b' (σ t) 0+κ (τ t)*b' (σ t) 1+κ (τ t)*b' (σ t) 2+κ (τ t)*b' (σ t) 3 := by
      have L := div_mul_cancel (a:=κ (τ t)*μ t) (show u (τ t)≠0 by have P:=up (τ t);grind only)
      have Z := div_mul_cancel (a:=(1:R)) (show u (τ t)≠0 by have P:=up (τ t);grind only)
      have H := congrArg (fun z:R=>z*(1/u (τ t))) L
      dsimp [μ,b₀,b₁,b₂,b₃] at *
      grind only
    have frac : c/4+c/4+c/4+c/4=c := by have H:=div_mul_cancel (a:=c) (show (4:R)≠0 by grind only);grind only
    simpa only [eq,frac,show Fin.castAdd 1 (0:Fin 4)=(0:Fin 5) from rfl,show Fin.castAdd 1 (1:Fin 4)=(1:Fin 5) from rfl,show Fin.castAdd 1 (2:Fin 4)=(2:Fin 5) from rfl,show Fin.castAdd 1 (3:Fin 4)=(3:Fin 5) from rfl] using P
  have smallScale t k (Y : R) (hy : Y/(u (τ t)*β (τ t) k)≤1/2) : 2*Y≤u (τ t)*β (τ t) k := by
    have pos := mul_pos (up (τ t)) (bp (τ t) k)
    have E := div_mul_cancel (a:=Y) (show u (τ t)*β (τ t) k≠0 by grind only)
    have M := AwgnFieldToolkit.mul_le_mul_of_nonneg_right hy (le_of_lt pos)
    have N := div_mul_cancel (a:=(1:R)) (show (2:R)≠0 by grind only)
    grind only
  have h01 : (0:Fin 4)≠1 := by decide
  have h02 : (0:Fin 4)≠2 := by decide
  have h03 : (0:Fin 4)≠3 := by decide
  have h21 : (2:Fin 4)≠1 := by decide
  have h31 : (3:Fin 4)≠1 := by decide
  have h32 : (3:Fin 4)≠2 := by decide
  have gcmp t i : 0<γ t i ∧ μ t*β (τ t) i≤2*γ t i ∧ γ t i≤2*(μ t*β (τ t) i) := by
    rcases fin_four_split i with e|e|e|e <;> subst i
    · have P := mul_pos (pm t) (bp (τ t) 0)
      simp only [γ,h01,h02,h03,ite_false,AwgnFieldToolkit.add_zero]
      grind only
    · have hh := h1 (τ t) (by dsimp [τ,σ];omega)
      have A := quad_correction_compared _ _ _ _ _ _ (mul_pos (up (τ t)) (bp (τ t) 1)) (Ip (τ t))
        (bpos (σ t) 0) (bpos (σ t) 1) (bpos (σ t) 2) (bpos (σ t) 3) (smallScale t 1 _ hh)
      simp only [γ,ite_true,μ,b₀,b₁,b₂,b₃]
      exact ⟨by grind only [A.1],by grind only [A.2.1],by grind only [A.2.2]⟩
    · have hh := h2 (τ t) (by dsimp [τ,σ];omega)
      have A := quad_correction_compared _ _ _ _ _ _ (mul_pos (up (τ t)) (bp (τ t) 2)) (Jp (τ t))
        (bpos (σ t) 1) (bpos (σ t) 0) (bpos (σ t) 2) (bpos (σ t) 3) (smallScale t 2 _ hh)
      simp only [γ,h21,ite_false,ite_true,μ,b₀,b₁,b₂,b₃]
      exact ⟨by grind only [A.1],by grind only [A.2.1],by grind only [A.2.2]⟩
    · have hh := h3 (τ t) (by dsimp [τ,σ];omega)
      have A := quad_correction_compared _ _ _ _ _ _ (mul_pos (up (τ t)) (bp (τ t) 3)) (Sp (τ t))
        (bpos (σ t) 2) (bpos (σ t) 0) (bpos (σ t) 1) (bpos (σ t) 3) (smallScale t 3 _ hh)
      simp only [γ,h31,h32,ite_false,ite_true,μ,b₀,b₁,b₂,b₃]
      exact ⟨by grind only [A.1],by grind only [A.2.1],by grind only [A.2.2]⟩
  let ν := fun t=>b' (σ t) 4*vg (τ t)
  have nP t : 0<ν t := mul_pos (bpos (σ t) 4) (vgp (τ t))
  have nL : RealConverges (fun t=>κ (τ t)*ν t/vg (τ t)) l := by
    have RE t : κ (τ t)*ν t/vg (τ t)=κ (τ t)*b' (σ t) 4 := by
      have nz : vg (τ t)≠0 := by have H:=vgp (τ t);grind only
      have h := div_mul_cancel (a:=κ (τ t)*ν t) nz
      have h' := div_mul_cancel (a:=(1:R)) nz
      have g := congrArg (fun a:R=>a*(1/vg (τ t))) h
      dsimp [ν] at *
      grind only
    have ae : a0 4=l := rfl
    have div1 (x : R) : x/1=x := by have H:=div_mul_cancel (a:=x) (show (1:R)≠0 by grind only);grind only
    simpa only [RE,τ,σ,ae,div1] using convergence_after_common_tail _ _ (bL (4:Fin 5)) (N1+N2+N3)
  have re t j : coordinates (C (τ t)) (b' (σ t)) j=coordinates (B (τ t)) (γ t) j+ν t*G (τ t) j := by
    rw [show C (τ t)=joinVectors (C0 (τ t)) (fun _ : Fin 1=>fun j=>vg (τ t)*G (τ t) j) from rfl,
      AwgnFieldProjection.join_coordinates]
    have h' : coordinates (fun _ : Fin 1=>fun j=>vg (τ t)*G (τ t) j) (fun i=>b' (σ t) (Fin.natAdd 4 i)) j=ν t*G (τ t) j := by
      rw [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
      dsimp [ν]
      grind only
    rw [h']
    suffices H : coordinates (C0 (τ t)) (fun i=>b' (σ t) (Fin.castAdd 1 i)) j=coordinates (B (τ t)) (γ t) j by rw [H]
    change coordinates (fourProbe _ _ _ _) _ j=_
    rw [four_probe_components]
    simp only [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
    change (b' (σ t) 0+b' (σ t) 1+b' (σ t) 2+b' (σ t) 3)*(u (τ t)*(β (τ t) 0*B (τ t) 0 j+
      (β (τ t) 1*B (τ t) 1 j+(β (τ t) 2*B (τ t) 2 j+β (τ t) 3*B (τ t) 3 j))))+
      (b' (σ t) 0-b' (σ t) 3)*(I (τ t)*B (τ t) 1 j)+(b' (σ t) 1-b' (σ t) 3)*(J (τ t)*B (τ t) 2 j)+
      (b' (σ t) 2-b' (σ t) 3)*(S (τ t)*B (τ t) 3 j)=_
    change _=γ t 0*B (τ t) 0 j+(γ t 1*B (τ t) 1 j+(γ t 2*B (τ t) 2 j+γ t 3*B (τ t) 3 j))
    simp only [γ,h01,h02,h03,h21,h31,h32,ite_false,ite_true,AwgnFieldToolkit.add_zero]
    unfold μ b₀ b₁ b₂ b₃
    grind only
  let X := fun t j=>coordinates (A (τ t)) (a' (σ t)) j+coordinates (B (τ t)) (γ t) j+ν t*G (τ t) j
  have O t i : dot (joinVectors E V i) (X t)=0 := by
    have f := orth (σ t) i
    have eq : (fun j=>coordinates (A (τ t)) (a' (σ t)) j+coordinates (C (τ t)) (b' (σ t)) j)=X t := by
      funext j; dsimp [X];rw [re];grind only
    simpa only [τ,eq] using f
  have zE t i : dot (E i) (X t)=0 := by simpa only [joinVectors,Fin.addCases_left] using O t (Fin.castAdd 5 i)
  have zp t : dot q (X t)=0 ∧ dot v (X t)=0 ∧ dot w (X t)=0 ∧ dot z (X t)=0 := by
    have p0 := O t (Fin.natAdd h (0:Fin 5))
    have p1 := O t (Fin.natAdd h (1:Fin 5))
    have p2 := O t (Fin.natAdd h (2:Fin 5))
    have p3 := O t (Fin.natAdd h (3:Fin 5))
    simp only [joinVectors,Fin.addCases_right] at p0 p1 p2 p3
    change dot (fourProbe q v w z 0) (X t)=0 at p0
    change dot (fourProbe q v w z 1) (X t)=0 at p1
    change dot (fourProbe q v w z 2) (X t)=0 at p2
    change dot (fourProbe q v w z 3) (X t)=0 at p3
    rw [dot_comm,(four_probe_dot q v w z (X t)).1] at p0
    rw [dot_comm,(four_probe_dot q v w z (X t)).2.1] at p1
    rw [dot_comm,(four_probe_dot q v w z (X t)).2.2.1] at p2
    rw [dot_comm,(four_probe_dot q v w z (X t)).2.2.2] at p3
    rw [dot_comm q,dot_comm v,dot_comm w,dot_comm z]
    grind only
  have ze t : dot e (X t)=0 := by
    have he := O t (Fin.natAdd h (Fin.natAdd 4 (0:Fin 1)))
    simpa only [V,joinVectors,Fin.addCases_right] using he
  refine ⟨(N1+N2+N3)+K,(fun t=>a' (σ t)),γ,μ,ν,?_,pm,?_,?_,nP,?_,?_⟩
  · intro t i;rw [tail];exact abox (σ t) i
  · simpa only [tail] using mL
  · intro t i;rw [tail];exact gcmp t i
  · simpa only [tail] using nL
  · exact ⟨fun t i=>by simpa only [tail] using zE t i,fun t=>by simpa only [tail] using (zp t).1,
      fun t=>by simpa only [tail] using (zp t).2.1,fun t=>by simpa only [tail] using (zp t).2.2.1,fun t=>by simpa only [tail] using (zp t).2.2.2,fun t=>by simpa only [tail] using ze t⟩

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
