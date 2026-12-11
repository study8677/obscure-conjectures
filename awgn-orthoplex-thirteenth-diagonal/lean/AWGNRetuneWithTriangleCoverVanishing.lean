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

private theorem three_probe_independent {d : Nat} (q v w : Fin d→R)
    (IND : CoordinateIndependent (Fin.cases q (Fin.cases v (fun _ : Fin 1=>w)))) :
    CoordinateIndependent (threeProbe q v w) := by
  intro c zero i
  let a : Fin 3→R := Fin.cases (c 0+c 1+c 2) (Fin.cases (c 0-c 2) (fun _ : Fin 1=>c 1-c 2))
  let B : Fin 3→Fin d→R := Fin.cases q (Fin.cases v (fun _ : Fin 1=>w))
  have Z l : finSum (fun j=>a j*B j l)=0 := by
    have H := zero l
    change coordinates (threeProbe q v w) c l=0 at H
    rw [three_probe_components] at H
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
      AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
    change (c 0+c 1+c 2)*q l+((c 0-c 2)*v l+(c 1-c 2)*w l)=0
    grind only
  have g0 : c 0+c 1+c 2=0 := IND a Z 0
  have g1 : c 0-c 2=0 := IND a Z 1
  have g2 : c 1-c 2=0 := IND a Z 2
  have R0 : c 0=0 := by grind only
  have R1 : c 1=0 := by grind only
  have R2 : c 2=0 := by grind only
  exact Fin.cases (motive:=fun u=>c u=0) R0 (Fin.cases (motive:=fun u=>c u.succ=0) R1 (fun l=>by have h:l=0:=Subsingleton.elim _ _;rw [h];exact R2)) i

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
theorem moving_retune_with_triangle_cover_vanishing {a h d : Nat}
    (E : Fin h→Fin d→R) (q v w : Fin d→R)
    (EInd : CoordinateIndependent E)
    (VI : CoordinateIndependent (Fin.cases q (Fin.cases v (fun _ : Fin 1=>w))))
    (Eq : ∀ i,dot (E i) q=0) (Ev : ∀ i,dot (E i) v=0) (Ew : ∀ i,dot (E i) w=0)
    (A : Nat→Fin a→Fin d→R) (B : Nat→Fin 3→Fin d→R)
    (α : Nat→Fin a→R) (D : Nat→Fin h→Fin a→R) (κ g u I J : Nat→R) (β : Nat→Fin 3→R)
    (κp : ∀ t,0<κ t) (gp : ∀ t,0<g t) (up : ∀ t,0<u t) (Ip : ∀ t,0<I t) (Jp : ∀ t,0<J t)
    (ap : ∀ t i,0<α t i) (bp : ∀ t i,0<β t i)
    (EL : ∀ i j,RealConverges (fun t=>coordinates (A t) (D t i) j) (E i j))
    (qL : ∀ j,RealConverges (fun t=>u t*coordinates (B t) (β t) j) (q j))
    (vL : ∀ j,RealConverges (fun t=>I t*B t 1 j) (v j))
    (wL : ∀ j,RealConverges (fun t=>J t*B t 2 j) (w j))
    (c : R) (cp : 0<c)
    (xL : ∀ j,RealConverges (fun t=>κ t*coordinates (A t) (α t) j) (-(c*q j)))
    (fineI : RealConverges (fun t=>I t/(u t*β t 1)) 0)
    (fineJ : RealConverges (fun t=>J t/(u t*β t 2)) 0)
    (gap : RealConverges (fun t=>g t/κ t) 0)
    (room : ∀ j i,∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (D t j i/(g t*α t i))≤C) :
    ∃ N : Nat,∃ θ : Nat→Fin a→R,∃ γ : Nat→Fin 3→R,∃ μ : Nat→R,
      (∀ t i,0<θ t i ∧ α (t+N) i≤2*θ t i ∧ θ t i≤2*α (t+N) i) ∧
      (∀ t,0<μ t) ∧ RealConverges (fun t=>κ (t+N)*μ t/u (t+N)) c ∧
      (∀ t i,0<γ t i ∧ μ t*β (t+N) i≤2*γ t i ∧ γ t i≤2*(μ t*β (t+N) i)) ∧
      let X := fun t j=>coordinates (A (t+N)) (θ t) j+coordinates (B (t+N)) (γ t) j
      (∀ t i,dot (E i) (X t)=0) ∧ (∀ t,dot q (X t)=0) ∧ (∀ t,dot v (X t)=0) ∧ (∀ t,dot w (X t)=0) ∧ ∀ j,RealConverges (fun t=>κ (t+N)*X t j) 0 := by
  let C := fun t=>threeProbe (fun j=>u t*coordinates (B t) (β t) j) (fun j=>I t*B t 1 j) (fun j=>J t*B t 2 j)
  let V := threeProbe q v w
  have EI : CoordinateIndependent (joinVectors E V) := AwgnFieldProjection.independent_orthogonal_join E V EInd
    (three_probe_independent q v w VI) (fun i j=>
      Fin.cases (motive:=fun j=>dot (E i) (V j)=0)
        (by rw [(three_probe_dot q v w (E i)).1,Eq,Ev,AwgnFieldToolkit.add_zero])
        (Fin.cases (motive:=fun j=>dot (E i) (V j.succ)=0)
          (by change dot (E i) (threeProbe q v w 1)=0;rw [(three_probe_dot q v w (E i)).2.1,Eq,Ew,AwgnFieldToolkit.add_zero])
          (fun l=>by
            have z : l=0 := Subsingleton.elim _ _
            subst l
            rw [show dot (E i) (V ((0:Fin 1).succ.succ))=_ from (three_probe_dot q v w (E i)).2.2,Eq,Ev,Ew]
            grind only)) j)
  have VL i j : RealConverges (fun t=>(1:R)*C t i j) (V i j) := by
    refine Fin.cases (motive:=fun i=>RealConverges (fun t=>(1:R)*C t i j) (V i j)) ?_ ?_ i
    · simpa only [C,V,threeProbe,Fin.cases_zero,Lean.Grind.Semiring.one_mul] using limit_add _ _ _ _ (qL j) (vL j)
    · refine Fin.cases (motive:=fun i=>RealConverges (fun t=>(1:R)*C t i.succ j) (V i.succ j)) ?_ ?_
      · simpa only [C,V,threeProbe,Fin.cases_succ,Fin.cases_zero,Lean.Grind.Semiring.one_mul] using limit_add _ _ _ _ (qL j) (wL j)
      · intro i
        simpa only [C,V,threeProbe,Fin.cases_succ,Lean.Grind.Semiring.one_mul] using
          limit_add _ _ _ _ (limit_add _ _ _ _ (qL j) (limit_neg _ _ (vL j))) (limit_neg _ _ (wL j))
  have anti : (fun j=> -(c*q j))=(fun j=> -(coordinates V (fun _=>c/3) j)) := by
    funext j
    rw [three_probe_components]
    have H := div_mul_cancel (a:=c) (show (3:R)≠0 by grind only)
    grind only
  have rooms := many_atom_signed_room_refine D g κ α gp κp ap gap room
  obtain ⟨K,a',b',abox,bpos,bL,orth,van⟩ := moving_many_atom_partial_physical_cancel E V EI A C α D κ
    (fun _ _=>1) κp ap (fun _ _=>by grind only) EL VL (fun j=> -(c*q j)) (fun _=>c/3)
    (fun _=>(dual_positive_quantities_nonzero _ _ cp (show (0:R)<3 by grind only)).2.2.2)
    anti xL (fun j i=>⟨2,by grind only,(rooms j i).2⟩)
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
    have H i : RealConverges (fun t=>κ (τ t)*b' (σ t) i) (c/3) := by
      have one (x : R) : x/1=x := by have H:=div_mul_cancel (a:=x) (show (1:R)≠0 by grind only);grind only
      simpa only [τ,σ,one] using convergence_after_common_tail _ _ (bL i) (N1+N2)
    have P := limit_add _ _ _ _ (limit_add _ _ _ _ (H 0) (H 1)) (H 2)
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
  have re t j : coordinates (C (τ t)) (b' (σ t)) j=coordinates (B (τ t)) (γ t) j := by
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
  let X := fun t j=>coordinates (A (τ t)) (a' (σ t)) j+coordinates (B (τ t)) (γ t) j
  have O t i : dot (joinVectors E V i) (X t)=0 := by
    have f := orth (σ t) i
    have eq : (fun j=>coordinates (A (τ t)) (a' (σ t)) j+coordinates (C (τ t)) (b' (σ t)) j)=X t := by
      funext j; dsimp [X];rw [re]
    simpa only [τ,eq] using f
  have zE t i : dot (E i) (X t)=0 := by simpa only [joinVectors,Fin.addCases_left] using O t (Fin.castAdd 3 i)
  have zp t : dot q (X t)=0 ∧ dot v (X t)=0 ∧ dot w (X t)=0 := by
    have p0 := O t (Fin.natAdd h (0:Fin 3))
    have p1 := O t (Fin.natAdd h (1:Fin 3))
    have p2 := O t (Fin.natAdd h (2:Fin 3))
    simp only [joinVectors,Fin.addCases_right] at p0 p1 p2
    change dot (threeProbe q v w 0) (X t)=0 at p0
    change dot (threeProbe q v w 1) (X t)=0 at p1
    change dot (threeProbe q v w 2) (X t)=0 at p2
    rw [dot_comm,(three_probe_dot q v w (X t)).1] at p0
    rw [dot_comm,(three_probe_dot q v w (X t)).2.1] at p1
    rw [dot_comm,(three_probe_dot q v w (X t)).2.2] at p2
    rw [dot_comm q,dot_comm v,dot_comm w]
    grind only
  have vv j : RealConverges (fun t=>κ (τ t)*X t j) 0 := by
    have L := convergence_after_common_tail _ _ (van j) (N1+N2)
    have eq t : coordinates (A (τ t)) (a' (σ t)) j+coordinates (C (τ t)) (b' (σ t)) j=X t j := by
      dsimp only [X]
      rw [re]
    simpa only [τ,σ,eq] using L
  refine ⟨(N1+N2)+K,(fun t=>a' (σ t)),γ,μ,?_,pm,?_,?_,?_⟩
  · intro t i;rw [tail];exact abox (σ t) i
  · simpa only [tail] using mL
  · intro t i;rw [tail];exact gcmp t i
  · exact ⟨fun t i=>by simpa only [tail] using zE t i,fun t=>by simpa only [tail] using (zp t).1,
      fun t=>by simpa only [tail] using (zp t).2.1,fun t=>by simpa only [tail] using (zp t).2.2,fun j=>by simpa only [tail] using vv j⟩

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
