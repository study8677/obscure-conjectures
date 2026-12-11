import AWGNFiveProbeMovingCancel
import AWGNFiveProbeRateComparison
namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_pos div_mul_cancel)


set_option maxHeartbeats 22000000 in
theorem moving_retune_with_five_probe_cover_core {a h d : Nat}
    (E : Fin h→Fin d→R) (q v w z x : Fin d→R)
    (EInd : CoordinateIndependent E)
    (VI : CoordinateIndependent (fiveProbeBasis q v w z x))
    (Eq : ∀ i,dot (E i) q=0) (Ev : ∀ i,dot (E i) v=0) (Ew : ∀ i,dot (E i) w=0) (Ez : ∀ i,dot (E i) z=0) (Ex : ∀ i,dot (E i) x=0)
    (A : Nat→Fin a→Fin d→R) (B : Nat→Fin 5→Fin d→R)
    (α : Nat→Fin a→R) (D : Nat→Fin h→Fin a→R) (κ g u I J S L : Nat→R) (β : Nat→Fin 5→R)
    (κp : ∀ t,0<κ t) (gp : ∀ t,0<g t) (up : ∀ t,0<u t) (Ip : ∀ t,0<I t) (Jp : ∀ t,0<J t) (Sp : ∀ t,0<S t) (Lp : ∀ t,0<L t)
    (ap : ∀ t i,0<α t i) (bp : ∀ t i,0<β t i)
    (EL : ∀ i j,RealConverges (fun t=>coordinates (A t) (D t i) j) (E i j))
    (qL : ∀ j,RealConverges (fun t=>u t*coordinates (B t) (β t) j) (q j))
    (vL : ∀ j,RealConverges (fun t=>I t*B t 1 j) (v j))
    (wL : ∀ j,RealConverges (fun t=>J t*B t 2 j) (w j))
    (zL : ∀ j,RealConverges (fun t=>S t*B t 3 j) (z j))
    (x₄L : ∀ j,RealConverges (fun t=>L t*B t 4 j) (x j))
    (c : R) (cp : 0<c)
    (xL : ∀ j,RealConverges (fun t=>κ t*coordinates (A t) (α t) j) (-(c*q j)))
    (fineI : RealConverges (fun t=>I t/(u t*β t 1)) 0)
    (fineJ : RealConverges (fun t=>J t/(u t*β t 2)) 0)
    (fineS : RealConverges (fun t=>S t/(u t*β t 3)) 0)
    (fineL : RealConverges (fun t=>L t/(u t*β t 4)) 0)
    (gap : RealConverges (fun t=>g t/κ t) 0)
    (room : ∀ j i,∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (D t j i/(g t*α t i))≤C) :
    ∃ N : Nat,∃ θ : Nat→Fin a→R,∃ γ : Nat→Fin 5→R,∃ μ : Nat→R,
      (∀ t i,0<θ t i ∧ α (t+N) i≤2*θ t i ∧ θ t i≤2*α (t+N) i) ∧
      (∀ t,0<μ t) ∧ RealConverges (fun t=>κ (t+N)*μ t/u (t+N)) c ∧
      (∀ t i,0<γ t i ∧ μ t*β (t+N) i≤2*γ t i ∧ γ t i≤2*(μ t*β (t+N) i)) ∧
      let X := fun t j=>coordinates (A (t+N)) (θ t) j+coordinates (B (t+N)) (γ t) j
      (∀ t i,dot (E i) (X t)=0) ∧ (∀ t,dot q (X t)=0) ∧ (∀ t,dot v (X t)=0) ∧ (∀ t,dot w (X t)=0) ∧ (∀ t,dot z (X t)=0) ∧ (∀ t,dot x (X t)=0) := by
  obtain ⟨K,a',b',abox,bpos,bL,orth⟩ := five_probe_moving_cancel E q v w z x EInd VI Eq Ev Ew Ez Ex
    A B α D κ g u I J S L β κp gp up Ip Jp Sp Lp ap bp EL qL vL wL zL x₄L c cp xL fineI fineJ fineS fineL gap room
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
  obtain ⟨N4,h4⟩ := small _ fineL
  let σ := fun t=>t+(N1+N2+N3+N4)
  let τ := fun t=>σ t+K
  have tail t : t+((N1+N2+N3+N4)+K)=τ t := by dsimp [τ,σ];omega
  let b0 := fun t=>b' (σ t) 0
  let b1 := fun t=>b' (σ t) 1
  let b2 := fun t=>b' (σ t) 2
  let b3 := fun t=>b' (σ t) 3
  let b4 := fun t=>b' (σ t) 4
  let μ := fun t=>(b0 t+b1 t+b2 t+b3 t+b4 t)*u (τ t)
  let γ := fun t i=>μ t*β (τ t) i+(if i=1 then (b0 t-b4 t)*I (τ t) else if i=2 then (b1 t-b4 t)*J (τ t) else if i=3 then (b2 t-b4 t)*S (τ t) else if i=4 then (b3 t-b4 t)*L (τ t) else 0)
  have pm t : 0<μ t := mul_pos (show 0<b0 t+b1 t+b2 t+b3 t+b4 t by
    have P0:=bpos (σ t) 0
    have P1:=bpos (σ t) 1
    have P2:=bpos (σ t) 2
    have P3:=bpos (σ t) 3
    have P4:=bpos (σ t) 4
    dsimp [b0,b1,b2,b3,b4];grind only) (up _)
  have mL : RealConverges (fun t=>κ (τ t)*μ t/u (τ t)) c := by
    have H i : RealConverges (fun t=>κ (τ t)*b' (σ t) i) (c/5) := by
      have one (x : R) : x/1=x := by have H:=div_mul_cancel (a:=x) (show (1:R)≠0 by grind only);grind only
      simpa only [τ,σ,one] using convergence_after_common_tail _ _ (bL i) (N1+N2+N3+N4)
    have P := limit_add _ _ _ _ (limit_add _ _ _ _ (limit_add _ _ _ _ (limit_add _ _ _ _ (H 0) (H 1)) (H 2)) (H 3)) (H 4)
    have eq t : κ (τ t)*μ t/u (τ t)=κ (τ t)*b' (σ t) 0+κ (τ t)*b' (σ t) 1+κ (τ t)*b' (σ t) 2+κ (τ t)*b' (σ t) 3+κ (τ t)*b' (σ t) 4 := by
      have L := div_mul_cancel (a:=κ (τ t)*μ t) (show u (τ t)≠0 by have P:=up (τ t);grind only)
      have Z := div_mul_cancel (a:=(1:R)) (show u (τ t)≠0 by have P:=up (τ t);grind only)
      have H := congrArg (fun z:R=>z*(1/u (τ t))) L
      dsimp [μ,b0,b1,b2,b3,b4] at *
      grind only
    have frac : c/5+c/5+c/5+c/5+c/5=c := by have H:=div_mul_cancel (a:=c) (show (5:R)≠0 by grind only);grind only
    simpa only [eq,frac] using P
  have smallScale t k (Y : R) (hy : Y/(u (τ t)*β (τ t) k)≤1/2) : 2*Y≤u (τ t)*β (τ t) k := by
    have pos := mul_pos (up (τ t)) (bp (τ t) k)
    have E := div_mul_cancel (a:=Y) (show u (τ t)*β (τ t) k≠0 by grind only)
    have M := AwgnFieldToolkit.mul_le_mul_of_nonneg_right hy (le_of_lt pos)
    have N := div_mul_cancel (a:=(1:R)) (show (2:R)≠0 by grind only)
    grind only
  have h01 : (0:Fin 5)≠1 := by decide
  have h02 : (0:Fin 5)≠2 := by decide
  have h03 : (0:Fin 5)≠3 := by decide
  have h04 : (0:Fin 5)≠4 := by decide
  have h12 : (1:Fin 5)≠2 := by decide
  have h13 : (1:Fin 5)≠3 := by decide
  have h14 : (1:Fin 5)≠4 := by decide
  have h21 : (2:Fin 5)≠1 := by decide
  have h23 : (2:Fin 5)≠3 := by decide
  have h24 : (2:Fin 5)≠4 := by decide
  have h31 : (3:Fin 5)≠1 := by decide
  have h32 : (3:Fin 5)≠2 := by decide
  have h34 : (3:Fin 5)≠4 := by decide
  have h41 : (4:Fin 5)≠1 := by decide
  have h42 : (4:Fin 5)≠2 := by decide
  have h43 : (4:Fin 5)≠3 := by decide
  have gcmp t i : 0<γ t i ∧ μ t*β (τ t) i≤2*γ t i ∧ γ t i≤2*(μ t*β (τ t) i) := by
    rcases five_probe_index_cases i with e|e|e|e|e <;> subst i
    · have P := mul_pos (pm t) (bp (τ t) 0)
      simp only [γ,h01,h02,h03,h04,ite_false,AwgnFieldToolkit.add_zero]
      grind only
    · have hh := h1 (τ t) (by dsimp [τ,σ];omega)
      have H := five_probe_rate_comparison _ _ _ _ _ _ _ (mul_pos (up (τ t)) (bp (τ t) 1)) (Ip (τ t))
        (bpos (σ t) 0) (bpos (σ t) 1) (bpos (σ t) 2) (bpos (σ t) 3) (bpos (σ t) 4) (smallScale t 1 _ hh)
      simp only [γ,ite_true,μ,b0,b1,b2,b3,b4]
      exact ⟨by grind only [H.1],by grind only [H.2.1],by grind only [H.2.2]⟩
    · have hh := h2 (τ t) (by dsimp [τ,σ];omega)
      have H := five_probe_rate_comparison _ _ _ _ _ _ _ (mul_pos (up (τ t)) (bp (τ t) 2)) (Jp (τ t))
        (bpos (σ t) 1) (bpos (σ t) 0) (bpos (σ t) 2) (bpos (σ t) 3) (bpos (σ t) 4) (smallScale t 2 _ hh)
      simp only [γ,h21,ite_false,ite_true,μ,b0,b1,b2,b3,b4]
      exact ⟨by grind only [H.1],by grind only [H.2.1],by grind only [H.2.2]⟩
    · have hh := h3 (τ t) (by dsimp [τ,σ];omega)
      have H := five_probe_rate_comparison _ _ _ _ _ _ _ (mul_pos (up (τ t)) (bp (τ t) 3)) (Sp (τ t))
        (bpos (σ t) 2) (bpos (σ t) 0) (bpos (σ t) 1) (bpos (σ t) 3) (bpos (σ t) 4) (smallScale t 3 _ hh)
      simp only [γ,h31,h32,ite_false,ite_true,μ,b0,b1,b2,b3,b4]
      exact ⟨by grind only [H.1],by grind only [H.2.1],by grind only [H.2.2]⟩
    · have hh := h4 (τ t) (by dsimp [τ,σ];omega)
      have H := five_probe_rate_comparison _ _ _ _ _ _ _ (mul_pos (up (τ t)) (bp (τ t) 4)) (Lp (τ t))
        (bpos (σ t) 3) (bpos (σ t) 0) (bpos (σ t) 1) (bpos (σ t) 2) (bpos (σ t) 4) (smallScale t 4 _ hh)
      simp only [γ,h41,h42,h43,ite_false,ite_true,μ,b0,b1,b2,b3,b4]
      exact ⟨by grind only [H.1],by grind only [H.2.1],by grind only [H.2.2]⟩
  let C := fun t=>fiveProbeCover (fun j=>u t*coordinates (B t) (β t) j)
    (fun j=>I t*B t 1 j) (fun j=>J t*B t 2 j) (fun j=>S t*B t 3 j) (fun j=>L t*B t 4 j)
  let V := fiveProbeCover q v w z x
  have re t j : coordinates (C (τ t)) (b' (σ t)) j=coordinates (B (τ t)) (γ t) j := by
    dsimp only [C]
    rw [five_probe_coordinates]
    simp only [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
    change (b' (σ t) 0+b' (σ t) 1+b' (σ t) 2+b' (σ t) 3+b' (σ t) 4)*(u (τ t)*(β (τ t) 0*B (τ t) 0 j+(β (τ t) 1*B (τ t) 1 j+(β (τ t) 2*B (τ t) 2 j+(β (τ t) 3*B (τ t) 3 j+β (τ t) 4*B (τ t) 4 j)))))+(b' (σ t) 0-b' (σ t) 4)*(I (τ t)*B (τ t) 1 j)+(b' (σ t) 1-b' (σ t) 4)*(J (τ t)*B (τ t) 2 j)+(b' (σ t) 2-b' (σ t) 4)*(S (τ t)*B (τ t) 3 j)+(b' (σ t) 3-b' (σ t) 4)*(L (τ t)*B (τ t) 4 j)=_
    change _=(γ t 0*B (τ t) 0 j+(γ t 1*B (τ t) 1 j+(γ t 2*B (τ t) 2 j+(γ t 3*B (τ t) 3 j+γ t 4*B (τ t) 4 j))))
    simp only [γ,h01,h02,h03,h04,h21,h31,h32,h41,h42,h43,ite_false,ite_true,AwgnFieldToolkit.add_zero]
    unfold μ b0 b1 b2 b3 b4
    grind only
  let X := fun t j=>coordinates (A (τ t)) (a' (σ t)) j+coordinates (B (τ t)) (γ t) j
  have O t i : dot (joinVectors E V i) (X t)=0 := by
    have f := orth (σ t) i
    have eq : (fun j=>coordinates (A (τ t)) (a' (σ t)) j+coordinates (C (τ t)) (b' (σ t)) j)=X t := by
      funext j; dsimp [X];rw [re]
    change dot (joinVectors E V i) (fun j=>coordinates (A (τ t)) (a' (σ t)) j+coordinates (C (τ t)) (b' (σ t)) j)=0 at f
    rwa [eq] at f
  have zE t i : dot (E i) (X t)=0 := by simpa only [joinVectors,Fin.addCases_left] using O t (Fin.castAdd 5 i)
  have zp t : dot q (X t)=0 ∧ dot v (X t)=0 ∧ dot w (X t)=0 ∧ dot z (X t)=0 ∧ dot x (X t)=0 := by
    apply (five_probe_orthogonal_iff q v w z x (X t)).1
    intro i
    simpa only [V,joinVectors,Fin.addCases_right] using O t (Fin.natAdd h i)
  refine ⟨(N1+N2+N3+N4)+K,(fun t=>a' (σ t)),γ,μ,?_,pm,?_,?_,?_⟩
  · intro t i;rw [tail];exact abox (σ t) i
  · simpa only [tail] using mL
  · intro t i;rw [tail];exact gcmp t i
  · exact ⟨fun t i=>by simpa only [tail] using zE t i,fun t=>by simpa only [tail] using (zp t).1,
      fun t=>by simpa only [tail] using (zp t).2.1,fun t=>by simpa only [tail] using (zp t).2.2.1,
      fun t=>by simpa only [tail] using (zp t).2.2.2.1,fun t=>by simpa only [tail] using (zp t).2.2.2.2⟩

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
