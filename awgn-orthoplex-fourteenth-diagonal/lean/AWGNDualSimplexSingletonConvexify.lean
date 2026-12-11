import AWGNDualSimplexConvexify
import AWGNDualSimplexSingletonSquareSolve

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates finSum finSum_scale)
open AwgnFieldToolkit (mul_pos mul_nonneg le_of_lt div_mul_cancel)

theorem simplex_box_rescaled_mass {n : Nat} (a b : Fin n→R)
    (ap : ∀ i,0<a i) (am : finSum a=1) (box : ∀ i,3*a i/4≤b i ∧ b i≤5*a i/4) :
    0<finSum b ∧ ∀ c:R,0<c→∀ i,0<c*b i ∧
      (c*finSum b)*a i≤2*(c*b i) ∧ c*b i≤2*((c*finSum b)*a i) := by
  have L := AwgnFieldProjection.finSum_le (fun i=>(3/4:R)*a i) b
    (fun i=>by have H:=(box i).1;grind only)
  have H := AwgnFieldProjection.finSum_le b (fun i=>(5/4:R)*a i)
    (fun i=>by have H:=(box i).2;grind only)
  rw [finSum_scale,am] at L H
  refine ⟨by grind only,fun c cp i=>?_⟩
  have ai := ap i
  have B := box i
  have bi : 0<b i := by have J:=mul_pos (show (0:R)<3/4 by grind only) ai;grind only
  have D := AwgnFieldToolkit.mul_le_mul_of_nonneg_right L (le_of_lt ai)
  have E := AwgnFieldToolkit.mul_le_mul_of_nonneg_right H (le_of_lt ai)
  have J := AwgnFieldToolkit.mul_nonneg (show (0:R)≤1/4 by grind only) (le_of_lt ai)
  have P : finSum b*a i≤2*b i := by grind only
  have Q : b i≤2*(finSum b*a i) := by grind only
  have F := AwgnFieldToolkit.mul_le_mul_of_nonneg_left P (le_of_lt cp)
  have G := AwgnFieldToolkit.mul_le_mul_of_nonneg_left Q (le_of_lt cp)
  exact ⟨mul_pos cp bi,by grind only,by grind only⟩

set_option maxHeartbeats 2500000 in
theorem dual_simplex_singleton_convexify {p q d : Nat}
    (A : Nat→Fin (p+1)→Fin d→R) (B : Nat→Fin (q+1)→Fin d→R) (Y : Nat→Fin d→R)
    (α θ : Nat→Fin (p+1)→R) (β γ : Nat→Fin (q+1)→R) (w u v r s : Nat→R) (c f : R)
    (ap : ∀ t i,0<α t i) (bp : ∀ t i,0<β t i) (am : ∀ t,finSum (α t)=1) (bm : ∀ t,finSum (β t)=1)
    (rp : ∀ t,0<r t) (sp : ∀ t,0<s t)
    (rl : RealConverges (fun t=>w t*r t/u t) c) (sl : RealConverges (fun t=>w t*s t/v t) f)
    (abox : ∀ t i,3*α t i/4≤θ t i ∧ θ t i≤5*α t i/4)
    (bbox : ∀ t i,3*β t i/4≤γ t i ∧ γ t i≤5*β t i/4)
    (al : RealConverges (fun t=>finSum (θ t)) 1) (bl : RealConverges (fun t=>finSum (γ t)) 1)
    (zero : ∀ t j,coordinates (A t) (θ t) j+r t*coordinates (B t) (γ t) j+s t*Y t j=0) :
    ∃ Θ : Nat→Fin (p+1)→R,∃ Γ : Nat→Fin (q+1)→R,∃ lam mu nu : Nat→R,
      (∀ t,0<lam t ∧ 0<mu t ∧ 0<nu t ∧ lam t+mu t+nu t=1) ∧
      RealConverges (fun t=>w t*(mu t/lam t)/u t) c ∧
      RealConverges (fun t=>w t*(nu t/lam t)/v t) f ∧
      (∀ t,finSum (Θ t)=lam t ∧ finSum (Γ t)=mu t) ∧
      (∀ t i,0<Θ t i ∧ lam t*α t i≤2*Θ t i ∧ Θ t i≤2*(lam t*α t i)) ∧
      (∀ t i,0<Γ t i ∧ mu t*β t i≤2*Γ t i ∧ Γ t i≤2*(mu t*β t i)) ∧
      ∀ t j,coordinates (A t) (Θ t) j+coordinates (B t) (Γ t) j+nu t*Y t j=0 := by
  let Ma := fun t=>finSum (θ t)
  let Mb := fun t=>finSum (γ t)
  have SA t := simplex_box_rescaled_mass (α t) (θ t) (ap t) (am t) (abox t)
  have SB t := simplex_box_rescaled_mass (β t) (γ t) (bp t) (bm t) (bbox t)
  let S := fun t=>Ma t+r t*Mb t+s t
  have sP t : 0<S t := by
    have A := (SA t).1
    have B := mul_pos (rp t) (SB t).1
    have C := sp t
    dsimp [S,Ma,Mb]
    grind only
  have sN t : S t≠0 := by have H:=sP t;grind only
  let a := fun t=>1/S t
  let b := fun t=>r t/S t
  let lam := fun t=>a t*Ma t
  let mu := fun t=>b t*Mb t
  let nu := fun t=>s t/S t
  let Θ := fun t i=>a t*θ t i
  let Γ := fun t i=>b t*γ t i
  have aP t : 0<a t := inverse_positive_of_positive _ (sP t)
  have bP t : 0<b t := (dual_positive_quantities_nonzero _ _ (rp t) (sP t)).2.2.2
  have nP t : 0<nu t := (dual_positive_quantities_nonzero _ _ (sp t) (sP t)).2.2.2
  have lP t : 0<lam t := mul_pos (aP t) (SA t).1
  have mP t : 0<mu t := mul_pos (bP t) (SB t).1
  have invS t : a t*S t=1 := div_mul_cancel (sN t)
  have eB t : b t=a t*r t := by dsimp [a,b];grind only
  have eN t : nu t=a t*s t := by dsimp [a,nu];grind only
  have Sone t : lam t+mu t+nu t=1 := by
    dsimp [lam,mu]
    rw [eB,eN]
    have H := invS t
    dsimp [S] at H
    grind only
  have amN t : Ma t≠0 := by have H:=(SA t).1;dsimp [Ma];grind only
  have invA : RealConverges (fun t=>1/Ma t) 1 := by
    have A := convergent_inverse_of_positive_limit Ma 1 (by grind only) al
    simpa only [show (1:R)/1=1 by grind only] using A
  have ratB t : mu t/lam t=r t*Mb t*(1/Ma t) := by
    have A := div_mul_cancel (a:=1) (amN t)
    have B := div_mul_cancel (a:=mu t) (show lam t≠0 by have H:=lP t;grind only)
    have C := div_mul_cancel (a:=1) (show lam t≠0 by have H:=lP t;grind only)
    have D := congrArg (fun x:R=>x*(1/lam t)) (show (r t*Mb t*(1/Ma t))*lam t=mu t by
      dsimp [lam,mu];rw [eB];grind only)
    grind only
  have ratC t : nu t/lam t=s t*(1/Ma t) := by
    have A := div_mul_cancel (a:=1) (amN t)
    have B := div_mul_cancel (a:=nu t) (show lam t≠0 by have H:=lP t;grind only)
    have C := div_mul_cancel (a:=1) (show lam t≠0 by have H:=lP t;grind only)
    have D := congrArg (fun x:R=>x*(1/lam t)) (show (s t*(1/Ma t))*lam t=nu t by
      dsimp [lam];rw [eN];grind only)
    grind only
  have rbL : RealConverges (fun t=>w t*(mu t/lam t)/u t) c := by
    have L := limit_mul _ _ _ _ (limit_mul _ _ _ _ rl bl) invA
    have e : (fun t=>w t*r t/u t*Mb t*(1/Ma t))=(fun t=>w t*(mu t/lam t)/u t) := by
      funext t;rw [ratB];grind only
    rwa [Lean.Grind.Semiring.mul_one,Lean.Grind.Semiring.mul_one,e] at L
  have rcL : RealConverges (fun t=>w t*(nu t/lam t)/v t) f := by
    have L := limit_mul _ _ _ _ sl invA
    have e : (fun t=>w t*s t/v t*(1/Ma t))=(fun t=>w t*(nu t/lam t)/v t) := by
      funext t;rw [ratC];grind only
    rwa [Lean.Grind.Semiring.mul_one,e] at L
  refine ⟨Θ,Γ,lam,mu,nu,fun t=>⟨lP t,mP t,nP t,Sone t⟩,rbL,rcL,fun t=>?_,
    fun t=>(SA t).2 _ (aP t),fun t=>(SB t).2 _ (bP t),fun t j=>?_⟩
  · dsimp [Θ,Γ,lam,mu,Ma,Mb]
    exact ⟨finSum_scale ..,finSum_scale ..⟩
  · unfold coordinates Θ Γ
    rw [show (fun i=>a t*θ t i*A t i j)=(fun i=>a t*(θ t i*A t i j)) by funext i;grind only,
      show (fun i=>b t*γ t i*B t i j)=(fun i=>b t*(γ t i*B t i j)) by funext i;grind only,
      finSum_scale,finSum_scale,eB,eN]
    have E := zero t j
    unfold coordinates at E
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
