import AWGNPhysicalDualExactBalance
import AWGNDegeneratePhysicalNegativeBudget

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent finSum)
open AwgnFieldToolkit (mul_pos mul_nonneg mul_le_mul_of_nonneg_left le_of_lt div_mul_cancel)

theorem dual_exact_balance_convexify {n d : Nat}
    (W : Nat→Fin n→Fin d→R) (hW : ∀ t,CoordinateIndependent (W t))
    (A B : Nat→Fin 2→Fin d→R) (α β θ γ : Nat→Fin 2→R) (r : Nat→R)
    (ar : ∀ t,finSum (α t)=1) (br : ∀ t,finSum (β t)=1)
    (rp : ∀ t,0<r t) (αp : ∀ t i,0<α t i) (βp : ∀ t i,0<β t i)
    (sumA : ∀ t,θ t 0+θ t 1=α t 0+α t 1)
    (sumB : ∀ t,γ t 0+γ t 1=r t*(β t 0+β t 1))
    (ha : ∀ t i,α t i/2≤θ t i ∧ θ t i≤2*α t i)
    (hb : ∀ t i,r t*β t i/2≤γ t i ∧ γ t i≤2*(r t*β t i))
    (blz : ∀ t j,θ t 0*orthogonalResidual (W t) (hW t) (A t 0) j+
      θ t 1*orthogonalResidual (W t) (hW t) (A t 1) j+
      γ t 0*orthogonalResidual (W t) (hW t) (B t 0) j+
      γ t 1*orthogonalResidual (W t) (hW t) (B t 1) j=0) :
    let lam := fun t=>(1:R)/(1+r t)
    let mu := fun t=>r t/(1+r t)
    let Θ := fun t i=>lam t*θ t i
    let Γ := fun t i=>lam t*γ t i
    (∀ t,0<lam t ∧ 0<mu t ∧ lam t+mu t=1 ∧ mu t/lam t=r t) ∧
    (∀ t,finSum (Θ t)=lam t ∧ finSum (Γ t)=mu t) ∧
    (∀ t i,0<Θ t i ∧ lam t*α t i≤2*Θ t i ∧ Θ t i≤2*(lam t*α t i)) ∧
    (∀ t i,0<Γ t i ∧ mu t*β t i≤2*Γ t i ∧ Γ t i≤2*(mu t*β t i)) ∧
    ∀ t,orthogonalResidual (W t) (hW t)
      (fun j=>coordinates (A t) (Θ t) j+coordinates (B t) (Γ t) j)=(fun _=>0) := by
  intro lam mu Θ Γ
  have den t : 0<1+r t := by have H:=rp t;grind only
  have lamp t : 0<lam t := inverse_positive_of_positive _ (den t)
  have mr t : mu t=lam t*r t := by dsimp [lam,mu];grind only
  have mup t : 0<mu t := by rw [mr];exact mul_pos (lamp t) (rp t)
  have wr t : lam t*(1+r t)=1 := div_mul_cancel (by have H:=den t;grind only)
  have add t : lam t+mu t=1 := by rw [mr];have H:=wr t;grind only
  have ratio t : mu t/lam t=r t := by
    have H := div_mul_cancel (a:=1) (show lam t≠0 by have P:=lamp t;grind only)
    rw [mr]
    grind only
  have sum2 (f : Fin 2→R) : finSum f=f 0+f 1 := by
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
      AwgnFieldProjection.finSum_zero_size]
    change f 0+(f 1+0)=_
    grind only
  refine ⟨fun t=>⟨lamp t,mup t,add t,ratio t⟩,?_,?_,?_,?_⟩
  · intro t
    have X := ar t
    have Y := br t
    rw [sum2] at X Y
    have S := sumA t
    have T := sumB t
    rw [X] at S
    rw [Y] at T
    simp only [sum2,Θ,Γ]
    constructor
    · grind only
    · rw [mr]
      grind only
  · intro t i
    obtain ⟨l,h⟩ := ha t i
    have m := mul_le_mul_of_nonneg_left l (le_of_lt (lamp t))
    have n := mul_le_mul_of_nonneg_left h (le_of_lt (lamp t))
    have k := mul_pos (lamp t) (αp t i)
    dsimp [Θ]
    grind only
  · intro t i
    obtain ⟨l,h⟩ := hb t i
    have m := mul_le_mul_of_nonneg_left l (le_of_lt (lamp t))
    have n := mul_le_mul_of_nonneg_left h (le_of_lt (lamp t))
    have k := mul_pos (lamp t) (mul_pos (rp t) (βp t i))
    rw [mr]
    dsimp [Γ]
    grind only
  · intro t
    let X := coordinates (A t) (Θ t)
    let Y := coordinates (B t) (Γ t)
    have Z : (fun j=>X j+Y j)=vectorMix X Y 1 1 := by
      funext j;unfold vectorMix;grind only
    change orthogonalResidual (W t) (hW t) (fun j=>X j+Y j)=(fun _=>0)
    rw [Z,orthogonal_residual_vector_mix]
    unfold X Y
    rw [weighted_projection_residual_commute,weighted_projection_residual_commute]
    funext j
    unfold vectorMix coordinates
    rw [sum2,sum2]
    have P := blz t j
    dsimp [Θ,Γ] at *
    grind only

set_option maxHeartbeats 1800000 in
theorem normalized_physical_pair_packets_convex_balance {n : Nat}
    (W : Nat→Fin n→Fin (n+3)→R) (W0 : Fin n→Fin (n+3)→R)
    (hW : ∀ t,CoordinateIndependent (W t))
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Wo : ∀ i,dot (W0 i) (W0 i)=1) (Woo : ∀ i j,i≠j→dot (W0 i) (W0 j)=0)
    (A B : Nat→Fin 2→Fin (n+3)→R) (s : Nat→R) (α β : Nat→Fin 2→R)
    (ar : ∀ t,finSum (α t)=1) (br : ∀ t,finSum (β t)=1)
    (w u : Nat→R) (wp : ∀ t,0<w t) (up : ∀ t,0<u t)
    (e f x : Fin (n+3)→R) (a b : R)
    (ep : 0<dot e e) (fp : 0<dot f f) (xp : 0<dot x x) (ab : a*b<0)
    (en : ∀ i,dot (W0 i) e=0) (fn : ∀ i,dot (W0 i) f=0) (xn : ∀ i,dot (W0 i) x=0)
    (ef : dot e f=0) (ex : dot e x=0) (fx : dot f x=0)
    (PA : normalizedPhysicalPairPacket W hW A s α w e (fun j=>a*x j))
    (PB : normalizedPhysicalPairPacket W hW B s β u f (fun j=>b*x j)) :
    ∃ J : Nat, ∃ Θ Γ : Nat→Fin 2→R, ∃ lam mu : Nat→R,
      (∀ t,0<lam t ∧ 0<mu t ∧ lam t+mu t=1) ∧
      RealConverges (fun t=>w (t+J)*(mu t/lam t)/u (t+J)) (-(a/b)) ∧
      (∀ t,finSum (Θ t)=lam t ∧ finSum (Γ t)=mu t) ∧
      (∀ t i,0<Θ t i ∧ lam t*α (t+J) i≤2*Θ t i ∧ Θ t i≤2*(lam t*α (t+J) i)) ∧
      (∀ t i,0<Γ t i ∧ mu t*β (t+J) i≤2*Γ t i ∧ Γ t i≤2*(mu t*β (t+J) i)) ∧
      ∀ t,orthogonalResidual (W (t+J)) (hW (t+J))
        (fun j=>coordinates (A (t+J)) (Θ t) j+coordinates (B (t+J)) (Γ t) j)=(fun _=>0) := by
  have αp : ∀ t i,0<α t i := PA.1
  have βp : ∀ t i,0<β t i := PB.1
  obtain ⟨J,θ,γ,r,rp,rl,sa,sb,da,db,Z⟩ := normalized_physical_pair_packets_exact_balance
    W W0 hW WL Wo Woo A B s α β w u wp up e f x a b ep fp xp ab en fn xn ef ex fx PA PB
  obtain ⟨p,m,hA,hB,zero⟩ := dual_exact_balance_convexify
    (fun t=>W (t+J)) (fun t=>hW (t+J)) (fun t=>A (t+J)) (fun t=>B (t+J))
    (fun t=>α (t+J)) (fun t=>β (t+J)) θ γ r (fun t=>ar _) (fun t=>br _) rp (fun t=>αp _)
    (fun t=>βp _) sa sb da db Z
  let lam := fun t=>(1:R)/(1+r t)
  let mu := fun t=>r t/(1+r t)
  refine ⟨J,fun t i=>lam t*θ t i,fun t i=>lam t*γ t i,lam,mu,
    fun t=>⟨(p t).1,(p t).2.1,(p t).2.2.1⟩,?_,m,hA,hB,zero⟩
  have E : (fun t=>w (t+J)*(mu t/lam t)/u (t+J))=(fun t=>w (t+J)*r t/u (t+J)) := by
    funext t
    have H : mu t/lam t=r t := (p t).2.2.2
    rw [H]
  rwa [E]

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
