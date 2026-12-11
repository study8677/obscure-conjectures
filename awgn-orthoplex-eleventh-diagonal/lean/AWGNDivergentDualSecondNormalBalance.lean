import AWGNMovingNormalSquareSolve
import AWGNEighthExteriorFiveSites
import AWGNGeneralPhysicalOppositeTransfer

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_pos div_mul_cancel)

def shiftedPairWeights (θ : Fin 2→R) (δ : R) : Fin 2→R :=
  Fin.cases (θ 0+δ) (fun _=>θ 1-δ)

theorem shifted_pair_weight_projection {d : Nat} (A : Fin 2→Fin d→R) (θ : Fin 2→R) (δ : R) (j : Fin d) :
    coordinates A (shiftedPairWeights θ δ) j=coordinates A θ j+δ*(A 0 j-A 1 j) := by
  unfold coordinates
  simp only [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,
    AwgnFieldToolkit.add_zero,shiftedPairWeights,Fin.cases_zero,Fin.cases_succ]
  grind only

theorem shifted_pair_weight_mass (θ : Fin 2→R) (δ : R) :
    finSum (shiftedPairWeights θ δ)=finSum θ := by
  simp only [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,
    AwgnFieldToolkit.add_zero,shiftedPairWeights,Fin.cases_zero,Fin.cases_succ]
  grind only

theorem pair_projection_sum {d : Nat} (A : Fin 2→Fin d→R) (u v : Fin 2→R) (c : R) (j : Fin d) :
    coordinates A (fun i=>u i+c*v i) j=coordinates A u j+c*coordinates A v j := by
  simp only [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,
    AwgnFieldToolkit.add_zero]
  grind only

theorem small_signed_weight_perturbation (x a b : R) (xp : 0<x)
    (al : -(1/8:R)*x≤a) (ah : a≤(1/8:R)*x)
    (bl : -(1/8:R)*x≤b) (bh : b≤(1/8:R)*x) :
    (0<x+a+b ∧ x≤2*(x+a+b) ∧ x+a+b≤2*x) ∧
    (0<x-a+b ∧ x≤2*(x-a+b) ∧ x-a+b≤2*x) := by
  have Q : (1/8:R)*8=1 := div_mul_cancel (by grind only)
  have U := mul_pos xp (show (0:R)<1/8 by grind only)
  grind only

set_option maxHeartbeats 2600000 in
theorem divergent_dual_second_normal_balance {n : Nat}
    (W : Nat→Fin n→Fin (n+4)→R) (W0 : Fin n→Fin (n+4)→R)
    (A B : Nat→Fin 2→Fin (n+4)→R) (Y : Nat→Fin (n+4)→R)
    (θ γ β : Nat→Fin 2→R) (a b u d k : Nat→R)
    (e f q y x : Fin (n+4)→R) (c : R)
    (wi : CoordinateIndependent W0)
    (ind : CoordinateIndependent (Fin.cases e (Fin.cases f (Fin.cases q (fun _ : Fin 1=>y)))))
    (wn : let C : Fin 4→Fin (n+4)→R := Fin.cases e (Fin.cases f (Fin.cases q (fun _ : Fin 1=>y)))
          ∀ i j,dot (W0 i) (C j)=0)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (aN : ∀ t i j,dot (W t i) (A t j)=0) (bN : ∀ t i j,dot (W t i) (B t j)=0)
    (yn : ∀ t i,dot (W t i) (Y t)=0)
    (aL : ∀ j,RealConverges (fun t=>a t*(A t 0 j-A t 1 j)) (e j))
    (bL : ∀ j,RealConverges (fun t=>b t*(B t 0 j-B t 1 j)) (f j))
    (uL : ∀ j,RealConverges (fun t=>u t*coordinates (B t) (β t) j) (q j))
    (dL : ∀ j,RealConverges (fun t=>d t*Y t j) (y j))
    (cp : 0<c) (opp : ∀ j,x j= -(c*y j))
    (kp : ∀ t,0<k t) (dp : ∀ t,0<d t)
    (tp : ∀ t i,0<θ t i) (gp : ∀ t i,0<γ t i)
    (rnA : ∀ i,RealConverges (fun t=>a t/k t/θ t i) 0)
    (rnB : ∀ i,RealConverges (fun t=>b t/k t/γ t i) 0)
    (rnC : ∀ i,RealConverges (fun t=>(u t/k t)*β t i/γ t i) 0)
    (base : ∀ j,RealConverges (fun t=>k t*(coordinates (A t) (θ t) j+coordinates (B t) (γ t) j)) (x j)) :
    ∃ J : Nat,∃ Θ Γ : Nat→Fin 2→R,∃ ν : Nat→R,
      (∀ t,0<ν t) ∧ RealConverges (fun t=>k (t+J)*ν t/d (t+J)) c ∧
      (∀ t i,0<Θ t i ∧ θ (t+J) i≤2*Θ t i ∧ Θ t i≤2*θ (t+J) i) ∧
      (∀ t i,0<Γ t i ∧ γ (t+J) i≤2*Γ t i ∧ Γ t i≤2*γ (t+J) i) ∧
      (∀ t j,coordinates (A (t+J)) (Θ t) j+coordinates (B (t+J)) (Γ t) j+ν t*Y (t+J) j=0) ∧
      (∀ t,finSum (Θ t)=finSum (θ (t+J))) ∧
      ∃ ε : Nat→R,RealConverges ε 0 ∧ ∀ t,finSum (Γ t)=finSum (γ (t+J))+
        (ε t*u (t+J)/k (t+J))*finSum (β (t+J)) := by
  let L0 : Fin 4→Fin (n+4)→R := Fin.cases e (Fin.cases f (Fin.cases q (fun _ : Fin 1=>y)))
  let C0 : Fin 4→R := Fin.cases 0 (Fin.cases 0 (Fin.cases 0 (fun _ : Fin 1=>c)))
  let L : Nat→Fin 4→Fin (n+4)→R := fun t=>Fin.cases
    (fun j=>a t*(A t 0 j-A t 1 j)) (Fin.cases (fun j=>b t*(B t 0 j-B t 1 j))
      (Fin.cases (fun j=>u t*coordinates (B t) (β t) j) (fun _=>fun j=>d t*Y t j)))
  let M := fun t j=>coordinates (A t) (θ t) j+coordinates (B t) (γ t) j
  have LL (i : Fin 4) j : RealConverges (fun t=>L t i j) (L0 i j) :=
    Fin.cases (aL j) (fun i=>Fin.cases (bL j) (fun i=>Fin.cases (uL j) (fun _=>dL j) i) i) i
  have nrm (t i : Nat) (r : Fin n) (v : Fin 4) : dot (W t r) (L t v)=0 := by
    refine Fin.cases ?_ (fun v=>Fin.cases ?_ (fun v=>Fin.cases ?_ (fun _=>?_) v) v) v
    · change dot _ (fun j=>a t*(A t 0 j-A t 1 j))=0
      rw [dot_scale_right_real,AwgnFieldProjection.dot_sub,aN,aN]
      grind only
    · change dot _ (fun j=>b t*(B t 0 j-B t 1 j))=0
      rw [dot_scale_right_real,AwgnFieldProjection.dot_sub,bN,bN]
      grind only
    · change dot _ (fun j=>u t*coordinates (B t) (β t) j)=0
      rw [dot_scale_right_real,AwgnFieldProjection.dot_coordinates]
      simp only [bN,AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero]
    · change dot _ (fun j=>d t*Y t j)=0
      rw [dot_scale_right_real,yn,AwgnFieldToolkit.mul_zero]
  have nM t i : dot (W t i) (fun j=> -(k t*M t j))=0 := by
    have src : (fun j=> -(k t*M t j))=(fun j=>(-k t)*M t j) := by funext j;grind only
    rw [src,dot_scale_right_real]
    unfold M
    rw [AwgnFieldProjection.dot_add_right,AwgnFieldProjection.dot_coordinates,AwgnFieldProjection.dot_coordinates]
    simp only [aN,bN,AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.zero_add]
  have rep : coordinates L0 C0=(fun j=> -(x j)) := by
    funext j
    unfold coordinates
    simp only [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,
      Fin.cases_zero,Fin.cases_succ,L0,C0,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_add,AwgnFieldToolkit.add_zero]
    rw [opp]
    grind only
  obtain ⟨J,C,CL,Ceq⟩ := moving_normal_square_basis_exact_tail W W0 L L0
    (fun t j=> -(k t*M t j)) (fun j=> -(x j)) C0 wi ind wn WL LL
    (fun j=>limit_neg _ _ (base j)) (fun t i j=>nrm t 0 i j) nM rep
  let ra := fun t=>C t 0*a (t+J)/k (t+J)
  let rb := fun t=>C t 1*b (t+J)/k (t+J)
  let rc := fun t=>C t 2*u (t+J)/k (t+J)
  let rd := fun t=>C t 3*d (t+J)/k (t+J)
  let T := fun t=>shiftedPairWeights (θ (t+J)) (ra t)
  let G := fun t i=>shiftedPairWeights (γ (t+J)) (rb t) i+rc t*β (t+J) i
  let SJ (g : Nat→R) (a : R) (h : RealConverges g a) := convergence_after_common_tail g a h J
  have room (c a b : Nat→R) (L : RealConverges c 0) (H : RealConverges (fun t=>a t/b t) 0) :
      RealConverges (fun t=>(c t*a t)/b t) 0 := by
    have X := limit_mul _ _ _ _ L H
    have E : (fun t=>c t*(a t/b t))=(fun t=>(c t*a t)/b t) := by funext t;grind only
    rwa [E,AwgnFieldToolkit.zero_mul] at X
  have ta i : RealConverges (fun t=>ra t/θ (t+J) i) 0 := by
    have V := room (fun t=>C t 0) (fun t=>a (t+J)/k (t+J)) (fun t=>θ (t+J) i) (CL 0) (SJ _ _ (rnA i))
    have E : (fun t=>ra t/θ (t+J) i)=(fun t=>(C t 0*(a (t+J)/k (t+J)))/θ (t+J) i) := by funext t;dsimp [ra];grind only
    rwa [E]
  have gb i : RealConverges (fun t=>rb t/γ (t+J) i) 0 := by
    have V := room (fun t=>C t 1) (fun t=>b (t+J)/k (t+J)) (fun t=>γ (t+J) i) (CL 1) (SJ _ _ (rnB i))
    have E : (fun t=>rb t/γ (t+J) i)=(fun t=>(C t 1*(b (t+J)/k (t+J)))/γ (t+J) i) := by funext t;dsimp [rb];grind only
    rwa [E]
  have gc i : RealConverges (fun t=>rc t*β (t+J) i/γ (t+J) i) 0 := by
    have V := room (fun t=>C t 2) (fun t=>(u (t+J)/k (t+J))*β (t+J) i) (fun t=>γ (t+J) i)
      (CL 2) (SJ _ _ (rnC i))
    have E : (fun t=>rc t*β (t+J) i/γ (t+J) i)=
        (fun t=>(C t 2*((u (t+J)/k (t+J))*β (t+J) i))/γ (t+J) i) := by funext t;dsimp [rc];grind only
    rwa [E]
  have box (b : Nat→Fin 2→R) (H : ∀ i,RealConverges (fun t=>b t i) 0) :
      ∃ N : Nat,∀ t,N≤t→∀ i, -(1/8:R)≤b t i ∧ b t i≤(1/8:R) := by
    apply general_finite_common_tail
    intro i
    have Pos : (0:R)<1/8 := by grind only
    obtain ⟨J,h⟩ := H i (1/8) Pos
    exact ⟨J,fun t jt=>by have P:=h t jt;grind only⟩
  obtain ⟨Ja,HA⟩ := box (fun t i=>ra t/θ (t+J) i) ta
  obtain ⟨Jb,HB⟩ := box (fun t i=>rb t/γ (t+J) i) gb
  obtain ⟨Jc,HC⟩ := box (fun t i=>rc t*β (t+J) i/γ (t+J) i) gc
  obtain ⟨Jd,HD⟩ := limit_strict_positive_eventually (CL 3) cp
  let h := Ja+Jb+Jc+Jd
  let σ := fun t=>t+h
  have ex t : σ t+J=t+(h+J) := Nat.add_assoc ..
  have kN t : k (t+J)≠0 := by have P:=kp (t+J);grind only
  have pos t : 0<C (σ t) 3 := HD _ (by dsimp [σ,h];omega)
  refine ⟨h+J,fun t=>T (σ t),fun t=>G (σ t),fun t=>rd (σ t),?_,?_,?_,?_,?_,?_,?_⟩
  · intro t
    exact (dual_positive_quantities_nonzero _ _ (mul_pos (pos t) (dp (σ t+J))) (kp (σ t+J))).2.2.2
  · have H := convergence_after_common_tail _ _ (CL 3) h
    have E : (fun t=>k (t+(h+J))*rd (σ t)/d (t+(h+J)))=(fun t=>C (σ t) 3) := by
      funext t
      rw [←ex]
      have U := div_mul_cancel (a:=C (σ t) 3*d (σ t+J)) (kN (σ t))
      have V := div_mul_cancel (a:=C (σ t) 3) (show d (σ t+J)≠0 by have H:=dp (σ t+J);grind only)
      dsimp only [rd]
      grind only
    rw [E]
    exact H
  · intro t i
    rw [←ex]
    have Est (l : Fin 2) := by
      have A := HA (σ t) (by dsimp [σ,h];omega) l
      have H := div_mul_cancel (a:=ra (σ t)) (show θ (σ t+J) l≠0 by have P:=tp (σ t+J) l;grind only)
      have P := tp (σ t+J) l
      have Lo := AwgnFieldToolkit.mul_le_mul_of_nonneg_right A.1 (le_of_lt P)
      have Hi := AwgnFieldToolkit.mul_le_mul_of_nonneg_right A.2 (le_of_lt P)
      rw [H] at Lo Hi
      have V := mul_pos P (show (0:R)<1/8 by grind only)
      exact small_signed_weight_perturbation _ _ 0 P Lo Hi (by grind only) (by grind only)
    refine Fin.cases ?_ (fun j=>?_) i
    · simpa only [T,shiftedPairWeights,Fin.cases_zero,AwgnFieldToolkit.add_zero] using (Est 0).1
    · have J0 : j=0 := Subsingleton.elim _ _
      subst j
      have E : (Fin.succ (0:Fin 1))=(1:Fin 2) := by decide
      simp only [T,shiftedPairWeights,Fin.cases_succ]
      simpa only [AwgnFieldToolkit.add_zero,E] using (Est (Fin.succ (0:Fin 1))).2
  · intro t i
    rw [←ex]
    have Est (l : Fin 2) := by
      have A := HB (σ t) (by dsimp [σ,h];omega) l
      have B := HC (σ t) (by dsimp [σ,h];omega) l
      have P := gp (σ t+J) l
      have H := div_mul_cancel (a:=rb (σ t)) (show γ (σ t+J) l≠0 by grind only)
      have Q := div_mul_cancel (a:=rc (σ t)*β (σ t+J) l) (show γ (σ t+J) l≠0 by grind only)
      have L1 := AwgnFieldToolkit.mul_le_mul_of_nonneg_right A.1 (le_of_lt P)
      have H1 := AwgnFieldToolkit.mul_le_mul_of_nonneg_right A.2 (le_of_lt P)
      have L2 := AwgnFieldToolkit.mul_le_mul_of_nonneg_right B.1 (le_of_lt P)
      have H2 := AwgnFieldToolkit.mul_le_mul_of_nonneg_right B.2 (le_of_lt P)
      rw [H] at L1 H1
      rw [Q] at L2 H2
      exact small_signed_weight_perturbation _ _ _ P L1 H1 L2 H2
    refine Fin.cases ?_ (fun j=>?_) i
    · simpa only [G,shiftedPairWeights,Fin.cases_zero] using (Est 0).1
    · have J0 : j=0 := Subsingleton.elim _ _
      subst j
      have E : (Fin.succ (0:Fin 1))=(1:Fin 2) := by decide
      simp only [G,shiftedPairWeights,Fin.cases_succ]
      simpa only [E] using (Est (Fin.succ (0:Fin 1))).2
  · intro t j
    rw [←ex]
    let r := σ t
    have H := congrFun (Ceq r) j
    unfold coordinates at H
    simp only [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,
      Fin.cases_zero,Fin.cases_succ,L,AwgnFieldToolkit.add_zero] at H
    change coordinates (A (r+J)) (T r) j+coordinates (B (r+J)) (G r) j+rd r*Y (r+J) j=0
    rw [show G r=(fun i=>shiftedPairWeights (γ (r+J)) (rb r) i+rc r*β (r+J) i) from rfl,
      pair_projection_sum,shifted_pair_weight_projection]
    rw [shifted_pair_weight_projection]
    have ka := div_mul_cancel (a:=C r 0*a (r+J)) (kN r)
    have kb := div_mul_cancel (a:=C r 1*b (r+J)) (kN r)
    have kc := div_mul_cancel (a:=C r 2*u (r+J)) (kN r)
    have kd := div_mul_cancel (a:=C r 3*d (r+J)) (kN r)
    change ra r*k (r+J)=_ at ka
    change rb r*k (r+J)=_ at kb
    change rc r*k (r+J)=_ at kc
    change rd r*k (r+J)=_ at kd
    dsimp only [M] at H
    have zeroM :
        k (r+J)*(coordinates (A (r+J)) (θ (r+J)) j + ra r*(A (r+J) 0 j-A (r+J) 1 j) +
          (coordinates (B (r+J)) (γ (r+J)) j+rb r*(B (r+J) 0 j-B (r+J) 1 j)+
          rc r*coordinates (B (r+J)) (β (r+J)) j)+rd r*Y (r+J) j)=0 := by
      calc
        _ = k (r+J)*(coordinates (A (r+J)) (θ (r+J)) j+coordinates (B (r+J)) (γ (r+J)) j)+
          ((ra r*k (r+J))*(A (r+J) 0 j-A (r+J) 1 j)+
           ((rb r*k (r+J))*(B (r+J) 0 j-B (r+J) 1 j)+
           ((rc r*k (r+J))*coordinates (B (r+J)) (β (r+J)) j+(rd r*k (r+J))*Y (r+J) j))) := by grind only
        _ = _ := by rw [ka,kb,kc,kd];grind only
    have Z := div_mul_cancel (a:=1) (kN r)
    have Y := congrArg (fun q:R=>q*(1/k (r+J))) zeroM
    grind only

  · intro t
    rw [←ex]
    exact shifted_pair_weight_mass _ _
  · refine ⟨fun t=>C (σ t) 2,convergence_after_common_tail _ _ (CL 2) h,fun t=>?_⟩
    rw [←ex]
    change finSum (G (σ t))=finSum (γ (σ t+J))+rc (σ t)*finSum (β (σ t+J))
    unfold G
    rw [AwgnFieldProjection.finSum_add,AwgnFieldProjection.finSum_scale,shifted_pair_weight_mass]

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
