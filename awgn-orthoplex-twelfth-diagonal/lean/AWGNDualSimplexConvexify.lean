import AWGNSimplexAdjustedConvexWeights

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates finSum finSum_scale)
open AwgnFieldToolkit (mul_pos mul_nonneg le_of_lt div_mul_cancel)

set_option maxHeartbeats 2200000 in
theorem dual_simplex_convexify {p q d : Nat}
    (A : Nat→Fin (p+1)→Fin d→R) (B : Nat→Fin (q+1)→Fin d→R)
    (α θ : Nat→Fin (p+1)→R) (β γ : Nat→Fin (q+1)→R) (w u r : Nat→R) (c : R)
    (ap : ∀ t i,0<α t i) (bp : ∀ t i,0<β t i) (am : ∀ t,finSum (α t)=1) (bm : ∀ t,finSum (β t)=1)
    (rp : ∀ t,0<r t) (rl : RealConverges (fun t=>w t*r t/u t) c)
    (abox : ∀ t i,3*α t i/4≤θ t i ∧ θ t i≤5*α t i/4)
    (bbox : ∀ t i,3*β t i/4≤γ t i ∧ γ t i≤5*β t i/4)
    (al : RealConverges (fun t=>finSum (θ t)) 1) (bl : RealConverges (fun t=>finSum (γ t)) 1)
    (zero : ∀ t j,coordinates (A t) (θ t) j+r t*coordinates (B t) (γ t) j=0) :
    ∃ Θ : Nat→Fin (p+1)→R,∃ Γ : Nat→Fin (q+1)→R,∃ lam mu : Nat→R,
      (∀ t,0<lam t ∧ 0<mu t ∧ lam t+mu t=1) ∧
      RealConverges (fun t=>w t*(mu t/lam t)/u t) c ∧
      (∀ t,finSum (Θ t)=lam t ∧ finSum (Γ t)=mu t) ∧
      (∀ t i,0<Θ t i ∧ lam t*α t i≤2*Θ t i ∧ Θ t i≤2*(lam t*α t i)) ∧
      (∀ t i,0<Γ t i ∧ mu t*β t i≤2*Γ t i ∧ Γ t i≤2*(mu t*β t i)) ∧
      ∀ t j,coordinates (A t) (Θ t) j+coordinates (B t) (Γ t) j=0 := by
  let Mb := fun t=>finSum (γ t)
  have boxB t : 3/4≤Mb t ∧ Mb t≤5/4 := by
    have L := AwgnFieldProjection.finSum_le (fun i=>(3/4:R)*β t i) (γ t) (fun i=>by have J:=(bbox t i).1;grind only)
    have H := AwgnFieldProjection.finSum_le (γ t) (fun i=>(5/4:R)*β t i) (fun i=>by have J:=(bbox t i).2;grind only)
    rw [finSum_scale,bm] at L H
    change _≤Mb t at L
    change Mb t≤_ at H
    grind only
  have Mbp t : 0<Mb t := by have H:=(boxB t).1;grind only
  let Rb := fun t=>r t*Mb t
  have Rbp t : 0<Rb t := mul_pos (rp t) (Mbp t)
  have RbL : RealConverges (fun t=>w t*Rb t/u t) c := by
    have T := limit_mul _ _ _ _ rl bl
    have E : (fun t=>w t*r t/u t*Mb t)=(fun t=>w t*Rb t/u t) := by funext t;dsimp [Rb];grind only
    rwa [E,Lean.Grind.Semiring.mul_one] at T
  obtain ⟨pos,asum,abox',ratio⟩ := simplex_adjusted_convex_weights α θ w u Rb c ap am Rbp RbL abox al
  let total := fun t=>finSum (θ t)+Rb t
  let lam := fun t=>finSum (θ t)/total t
  let mu := fun t=>Rb t/total t
  let Θ := fun t i=>θ t i/total t
  let Γ := fun t i=>r t*γ t i/total t
  have den t : 0<total t := (pos t).1
  have nz t : total t≠0 := by have H:=den t;grind only
  have Γe t i : Γ t i=(r t/total t)*γ t i := by dsimp [Γ];grind only
  have μe t : mu t=(r t/total t)*Mb t := by dsimp [mu,Rb];grind only
  have Γs t : finSum (Γ t)=mu t := by rw [funext (Γe t),finSum_scale,μe]
  refine ⟨Θ,Γ,lam,mu,fun t=>(pos t).2,ratio,fun t=>⟨asum t,Γs t⟩,?_,?_,?_⟩
  · intro t i
    have H := abox' t i
    exact ⟨H.1,H.2.1,by have K:=H.2.2;grind only⟩
  · intro t i
    have kp := (dual_positive_quantities_nonzero _ _ (rp t) (den t)).2.2.2
    have P := bbox t i
    have Q := bp t i
    have γp : 0<γ t i := by have J:=mul_pos (show (0:R)<3/4 by grind only) Q;grind only
    rw [Γe,μe]
    refine ⟨mul_pos kp γp,?_,?_⟩
    · have L := AwgnFieldToolkit.mul_le_mul_of_nonneg_right (boxB t).2 (le_of_lt Q)
      have E : Mb t*β t i≤2*γ t i := by
        have M := mul_nonneg (show (0:R)≤1/4 by grind only) (le_of_lt Q)
        grind only
      have J := AwgnFieldToolkit.mul_le_mul_of_nonneg_left E (le_of_lt kp)
      grind only
    · have L := AwgnFieldToolkit.mul_le_mul_of_nonneg_right (boxB t).1 (le_of_lt Q)
      have E : γ t i≤2*(Mb t*β t i) := by
        have M := mul_nonneg (show (0:R)≤1/4 by grind only) (le_of_lt Q)
        grind only
      have J := AwgnFieldToolkit.mul_le_mul_of_nonneg_left E (le_of_lt kp)
      grind only
  · intro t j
    have scale {n : Nat} (X : Fin n→Fin d→R) (v : Fin n→R) (a : R) :
        coordinates X (fun i=>a*v i) j=a*coordinates X v j := by
      unfold coordinates
      rw [←finSum_scale]
      congr 1
      funext i;grind only
    have E : Θ t=(fun i=>(1/total t)*θ t i) := by funext i;dsimp [Θ];grind only
    rw [E,funext (Γe t),scale,scale]
    have J := congrArg (fun x:R=>(1/total t)*x) (zero t j)
    grind only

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
