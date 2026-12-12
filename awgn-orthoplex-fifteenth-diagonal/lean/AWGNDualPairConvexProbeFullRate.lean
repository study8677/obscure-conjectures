import AWGNDualPairConvexProbeBalance
import AWGNDualPairFixedProbeFullRate

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent finSum)
open AwgnFieldToolkit (mul_pos mul_nonneg mul_le_mul_of_nonneg_left le_of_lt div_mul_cancel)

set_option maxHeartbeats 1700000 in
theorem dual_pair_convex_fixed_probe_balance_with_full_rate {n d : Nat}
    (W : Nat→Fin n→Fin d→R) (hW : ∀ t,CoordinateIndependent (W t))
    (A B : Nat→Fin 2→Fin d→R) (s : Nat→R) (α β : Nat→Fin 2→R)
    (ar : ∀ t,finSum (α t)=1) (br : ∀ t,finSum (β t)=1)
    (w u : Nat→R) (wp : ∀ t,0<w t) (up : ∀ t,0<u t)
    (e f x : Fin d→R) (a b : R)
    (ep : 0<dot e e) (fp : 0<dot f f) (xp : 0<dot x x) (ab : a*b<0)
    (ef : dot e f=0) (ex : dot e x=0) (fx : dot f x=0)
    (PA : normalizedPhysicalPairPacket W hW A s α w e (fun j=>a*x j))
    (PB : normalizedPhysicalPairPacket W hW B s β u f (fun j=>b*x j)) :
    ∃ J : Nat, ∃ Θ Γ : Nat→Fin 2→R, ∃ lam mu : Nat→R,
      (∀ t,0<lam t ∧ 0<mu t ∧ lam t+mu t=1) ∧
      RealConverges (fun t=>w (t+J)*(mu t/lam t)/u (t+J)) (-(a/b)) ∧
      (∀ t,finSum (Θ t)=lam t ∧ finSum (Γ t)=mu t) ∧
      (∀ t i,0<Θ t i ∧ lam t*α (t+J) i≤2*Θ t i ∧ Θ t i≤2*(lam t*α (t+J) i)) ∧
      (∀ t i,0<Γ t i ∧ mu t*β (t+J) i≤2*Γ t i ∧ Γ t i≤2*(mu t*β (t+J) i)) ∧
      let ref : Fin 3→Fin d→R := Fin.cases e (Fin.cases f (fun _ : Fin 1=>x))
      let Y := fun t=>orthogonalResidual (W (t+J)) (hW (t+J))
        (fun j=>coordinates (A (t+J)) (Θ t) j+coordinates (B (t+J)) (Γ t) j)
      (∀ t i,dot (ref i) (Y t)=0) ∧
      ∀ j,RealConverges (fun t=>(w (t+J)/lam t)*Y t j) 0 := by
  have αp : ∀ t i,0<α t i := PA.1
  have βp : ∀ t i,0<β t i := PB.1
  obtain ⟨J,θ,γ,r,rp,rl,sa,sb,da,db,Z,ZL⟩ := dual_pair_exact_fixed_probe_balance_with_full_rate
    W hW A B s α β w u wp up e f x a b ep fp xp ab ef ex fx PA PB
  have sum2 (v : Fin 2→R) : finSum v=v 0+v 1 := by
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
      AwgnFieldProjection.finSum_zero_size]
    change v 0+(v 1+0)=_
    grind only
  have SA t := sa t
  have SB t := sb t
  simp only [sum2] at SA SB
  obtain ⟨p,m,hA,hB⟩ := dual_pair_convex_weight_comparability
    (fun t=>α (t+J)) (fun t=>β (t+J)) θ γ r (fun t=>ar _) (fun t=>br _) rp
    (fun t=>αp _) (fun t=>βp _) SA SB da db
  let lam := fun t=>(1:R)/(1+r t)
  let mu := fun t=>r t/(1+r t)
  refine ⟨J,fun t i=>lam t*θ t i,fun t i=>lam t*γ t i,lam,mu,
    fun t=>⟨(p t).1,(p t).2.1,(p t).2.2.1⟩,?_,m,hA,hB,?_⟩
  · have E : (fun t=>w (t+J)*(mu t/lam t)/u (t+J))=(fun t=>w (t+J)*r t/u (t+J)) := by
      funext t
      have H : mu t/lam t=r t := (p t).2.2.2
      rw [H]
    rwa [E]
  · intro ref Y
    let Y0 := fun t=>orthogonalResidual (W (t+J)) (hW (t+J))
      (fun j=>coordinates (A (t+J)) (θ t) j+coordinates (B (t+J)) (γ t) j)
    have same t : Y t=(fun j=>lam t*Y0 t j) := by
      let k := t+J
      have coord (A : Fin 2→Fin d→R) (v : Fin 2→R) l :
          coordinates A (fun i=>lam t*v i) l=lam t*coordinates A v l := by
        unfold coordinates
        rw [←AwgnFieldProjection.finSum_scale]
        congr 1
        funext i
        grind only
      have E : (fun l=>coordinates (A k) (fun i=>lam t*θ t i) l+coordinates (B k) (fun i=>lam t*γ t i) l)=
          (fun l=>lam t*(coordinates (A k) (θ t) l+coordinates (B k) (γ t) l)) := by
        funext l
        rw [coord,coord]
        grind only
      change orthogonalResidual (W k) (hW k) _=_
      rw [E,fixed_frame_residual_scale]
    refine ⟨fun t i=>?_,fun j=>?_⟩
    · rw [same t,dot_scale_right_real]
      have H : dot (ref i) (Y0 t)=0 := Z t i
      rw [H,AwgnFieldToolkit.mul_zero]
    · have E : (fun t=>(w (t+J)/lam t)*Y t j)=(fun t=>w (t+J)*Y0 t j) := by
        funext t
        rw [same t]
        have H := div_mul_cancel (a:=w (t+J)) (show lam t≠0 by have J:=(p t).1;grind only)
        grind only
      rw [E]
      exact ZL j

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
