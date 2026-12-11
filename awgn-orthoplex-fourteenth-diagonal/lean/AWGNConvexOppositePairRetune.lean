import AWGNOppositePairRayRetune

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)
open AwgnFieldToolkit (div_mul_cancel le_of_lt mul_le_mul_of_nonneg_right)

theorem finite_density_retune_ratio (δ u β : Nat→R) (D : R)
    (up : ∀ t,0<u t) (bp : ∀ t,0<β t)
    (δL : RealConverges (fun t=>δ t/u t) 0)
    (uL : RealConverges (fun t=>u t/β t) D) :
    RealConverges (fun t=>δ t/β t) 0 := by
  have L := limit_mul _ _ _ _ δL uL
  have E : (fun t=>δ t/u t*(u t/β t))=(fun t=>δ t/β t) := by
    funext t
    have A := div_mul_cancel (a:=δ t) (show u t≠0 by have P:=up t;grind only)
    have B := div_mul_cancel (a:=u t) (show β t≠0 by have P:=bp t;grind only)
    have C := div_mul_cancel (a:=δ t) (show β t≠0 by have P:=bp t;grind only)
    have W := div_mul_cancel (a:=1) (show β t≠0 by have P:=bp t;grind only)
    grind only
  rwa [E,AwgnFieldToolkit.zero_mul] at L

set_option maxHeartbeats 2100000 in
theorem moving_convex_pair_ray_retune {d : Nat}
    (Z : Nat→Fin 2→Fin d→R) (E : Nat→Fin d→R)
    (β inv : Nat→Fin 2→R) (v : Fin 2→Fin d→R) (e : Fin d→R)
    (D : Fin 2→R)
    (bp : ∀ t i,0<β t i) (ip : ∀ t i,0<inv t i)
    (bm : ∀ t,finSum (β t)=1)
    (density : ∀ i,RealConverges (fun t=>inv t i/β t i) (D i))
    (zL : ∀ i j,RealConverges (fun t=>inv t i*Z t i j) (v i j))
    (eL : ∀ j,RealConverges (fun t=>E t j) (e j))
    (pos : 0<dot e (v 0)) (neg : dot e (v 1)<0)
    (S : RealConverges (fun t=>dot (E t) (coordinates (Z t) (β t))) 0) :
    ∃ J : Nat,∃ γ : Nat→Fin 2→R,
      (∀ t,finSum (γ t)=1) ∧
      (∀ t i,0<γ t i ∧ β (t+J) i≤2*γ t i ∧ γ t i≤2*β (t+J) i) ∧
      (∀ t,dot (E (t+J)) (coordinates (Z (t+J)) (γ t))=0) ∧
      ∀ j,RealConverges (fun t=>coordinates (Z (t+J)) (γ t) j-coordinates (Z (t+J)) (β (t+J)) j) 0 := by
  obtain ⟨J,δ,uL,vL,eq,diff⟩ := retune_moving_pair_with_normalized_opposition
    (fun t=>Z t 0) (fun t=>Z t 1) E (v 0) (v 1) e
    (fun t=>inv t 0) (fun t=>inv t 1) (fun t=>dot (E t) (coordinates (Z t) (β t)))
    (fun t=>ip t 0) (fun t=>ip t 1) (zL 0) (zL 1) eL pos neg S
  have l (i : Fin 2) : RealConverges (fun t=>δ t/β (t+J) i) 0 := by
    apply finite_density_retune_ratio δ (fun t=>inv (t+J) i) (fun t=>β (t+J) i) (D i)
      (fun t=>ip _ i) (fun t=>bp _ i) _ (convergence_after_common_tail _ _ (density i) J)
    exact Fin.cases uL (fun j=>by
      have K : j.succ=(1:Fin 2) := Fin.ext (by change j.val+1=1;have h:=j.isLt;omega)
      rw [K]
      exact vL) i
  obtain ⟨I,lim⟩ := general_finite_common_tail (fun t i=> -(1/4:R)≤δ t/β (t+J) i ∧ δ t/β (t+J) i≤1/4) (fun i=>by
    obtain ⟨N,H⟩ := l i (1/4) (by grind only)
    exact ⟨N,fun t nt=>by have P:=H t nt;grind only⟩)
  let tail := fun t=>t+I
  let T := I+J
  let g : Nat→Fin 2→R := fun t=>Fin.cases (β (t+T) 0+δ (tail t))
     (fun _ : Fin 1=>β (t+T) 1-δ (tail t))
  have times t : tail t+J=t+T := by dsimp [tail,T];omega
  have sum2 (a : Fin 2→R) : finSum a=a 0+a 1 := by
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
      AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
    rfl
  have expr (t : Nat) (a : Fin 2→R) j :
      coordinates (Z t) a j=a 0*Z t 0 j+a 1*Z t 1 j := by
    unfold coordinates
    rw [sum2]
  refine ⟨T,g,fun t=>?_,fun t i=>?_,fun t=>?_,fun j=>?_⟩
  · rw [sum2]
    have A := bm (t+T)
    rw [sum2] at A
    change (β (t+T) 0+δ (tail t))+(β (t+T) 1-δ (tail t))=1
    grind only
  · have bounds (i : Fin 2) : -(β (t+T) i/4)≤δ (tail t) ∧ δ (tail t)≤β (t+T) i/4 := by
      have H := lim (tail t) (by dsimp [tail];omega) i
      rw [times] at H
      have bpos := bp (t+T) i
      have C := div_mul_cancel (a:=δ (tail t)) (show β (t+T) i≠0 by grind only)
      have Q := div_mul_cancel (a:=β (t+T) i) (show (4:R)≠0 by grind only)
      have A := mul_le_mul_of_nonneg_right H.1 (le_of_lt bpos)
      have B := mul_le_mul_of_nonneg_right H.2 (le_of_lt bpos)
      grind only
    have one (x r : R) (xp : 0<x) (hx : -(x/4)≤r ∧ r≤x/4) :
        (0<x+r ∧ x≤2*(x+r) ∧ x+r≤2*x) ∧ (0<x-r ∧ x≤2*(x-r) ∧ x-r≤2*x) := by
      have H := div_mul_cancel (a:=x) (show (4:R)≠0 by grind only)
      grind only
    refine Fin.cases ?_ (fun j=>?_) i
    · exact (one _ _ (bp _ 0) (bounds 0)).1
    · have K : j=0 := Fin.ext (by change j.val=0; have h:=j.isLt;omega)
      subst j
      exact (one _ _ (bp _ 1) (bounds 1)).2
  · have h : coordinates (Z (t+T)) (g t)=(fun j=>coordinates (Z (t+T)) (β (t+T)) j+
        δ (tail t)*(Z (t+T) 0 j-Z (t+T) 1 j)) := by
      funext j
      rw [expr,expr]
      change (β (t+T) 0+δ (tail t))*Z (t+T) 0 j+(β (t+T) 1-δ (tail t))*Z (t+T) 1 j=_
      grind only
    rw [h,AwgnFieldProjection.dot_comm (E _),dot_add_left_real,dot_scale_left_real,AwgnFieldProjection.dot_comm _ (E _),AwgnFieldProjection.dot_comm (fun j=>Z _ 0 j-Z _ 1 j),AwgnFieldProjection.dot_sub]
    have Q := eq (tail t)
    rwa [times] at Q
  · have L := convergence_after_common_tail _ _ (diff j) I
    have E' : (fun t=>δ (tail t)*(Z (tail t+J) 0 j-Z (tail t+J) 1 j))=
        (fun t=>coordinates (Z (t+T)) (g t) j-coordinates (Z (t+T)) (β (t+T)) j) := by
      funext t
      rw [times,expr,expr]
      change _=(β (t+T) 0+δ (tail t))*Z (t+T) 0 j+(β (t+T) 1-δ (tail t))*Z (t+T) 1 j-_
      grind only
    rwa [E'] at L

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
