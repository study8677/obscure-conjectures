import AWGNPairRegularFreeRates
import AWGNNestedFineCrossPhysical

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)
open AwgnFieldToolkit (le_of_lt mul_pos mul_nonneg div_mul_cancel mul_le_mul_of_nonneg_left)

set_option maxHeartbeats 2500000 in
theorem pair_regular_sharp_family {a d : Nat}
    (s : Nat→R) (Z : Nat→Fin a→Fin d→R) (u g : Nat→Fin a→R) (η : Nat→R)
    (grp : Fin a→Nat) (K : R) (l h : Fin a→R)
    (gp : ∀ t i,0<g t i) (ηp : ∀ t,0<η t) (lp : ∀ i,0<l i) (h0 : ∀ i,0≤h i)
    (lo : ∀ t i,l i*η t*g t i≤u t i) (hi : ∀ t i,u t i≤h i*η t*g t i)
    (small : ∀ i,RealConverges (fun t=>s t/g t i) 0)
    (bounded : ∀ i j,grp i≠grp j→∃ C:R,0≤C ∧
      ∀ t,(g t i*g t j)*(K-dot (Z t i) (Z t j))≤C) :
    ∀ i j,grp i≠grp j→NestedDirectedSharpGauges s (fun t=>u t i) (fun t=>u t j)
      (fun t=>K-dot (Z t i) (Z t j)) := by
  intro i j e
  obtain ⟨C,C0,B⟩ := bounded i j e
  exact ⟨(fun t=>g t i),(fun t=>g t j),η,l i,h j,C,(fun t=>gp t i),(fun t=>gp t j),ηp,lp i,h0 j,C0,
    (fun t=>lo t i),(fun t=>hi t j),B,small i⟩

set_option maxHeartbeats 2400000 in
theorem scaled_deficit_of_canonical_raw_limits {d : Nat}
    (X Y : Nat→Fin d→R) (v w : Nat→R) (x y : Fin d→R) (K : R)
    (vL : RealConverges v 0) (wL : RealConverges w 0)
    (xL : ∀ j,RealConverges (fun t=>v t*X t j) (x j))
    (yL : ∀ j,RealConverges (fun t=>w t*Y t j) (y j)) :
    RealConverges (fun t=>v t*w t*(K-dot (X t) (Y t))) (-(dot x y)) := by
  have D := limit_dot _ _ _ _ xL yL
  have Eq t : dot (fun j=>v t*X t j) (fun j=>w t*Y t j)=(v t*w t)*dot (X t) (Y t) := by
    rw [dot_scale_left_real,dot_scale_right_real];grind only
  have D' : RealConverges (fun t=>(v t*w t)*dot (X t) (Y t)) (dot x y) := by simpa only [Eq] using D
  have V := limit_mul _ _ _ _ vL wL
  rw [AwgnFieldToolkit.zero_mul] at V
  have U := limit_mul _ _ _ _ V (limit_const K)
  rw [AwgnFieldToolkit.zero_mul] at U
  have H := limit_add _ _ _ _ U (limit_neg _ _ D')
  have E t : (v t*w t)*K+ -((v t*w t)*dot (X t) (Y t))=(v t*w t)*(K-dot (X t) (Y t)) := by grind only
  simpa only [E,AwgnFieldToolkit.zero_add] using H

set_option maxHeartbeats 2100000 in
theorem scaled_one_sided_macro_deficit_atom_bound {a d : Nat}
    (X : Nat→Fin a→Fin d→R) (Y : Nat→Fin d→R)
    (α : Nat→Fin a→R) (v w : Nat→R) (K L : R)
    (α0 : ∀ t i,0≤α t i) (α1 : ∀ t,finSum (α t)=1)
    (v0 : ∀ t,0≤v t) (w0 : ∀ t,0≤w t)
    (cap : ∀ t i,dot (X t i) (Y t)≤K)
    (h : RealConverges (fun t=>v t*w t*(K-dot (coordinates (X t) (α t)) (Y t))) L) :
    ∃ C:R,0<C ∧ ∀ t i,(v t*α t i)*w t*(K-dot (X t i) (Y t))≤C := by
  let B : Nat→Fin 1→Fin d→R := fun t _=>Y t
  let one : Fin 1→R := fun _=>1
  have one1 : finSum one=1 := by
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size]
    change (1:R)+0=1
    grind only
  have eq t : coordinates (B t) one=Y t := by
    funext j
    rw [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size]
    change 1*(Y t j)+0=_
    grind only
  obtain ⟨C,Cp,Db⟩ := nested_macro_atom_normalized_cross_bound X B α (fun _=>one) v w K L
    α0 (fun _ _=>by dsimp [one];grind only) α1 (fun _=>one1) v0 w0 (fun t i _=>cap t i)
    (by simpa only [eq] using h)
  exact ⟨C,Cp,fun t i=>by simpa only [B,one,Lean.Grind.Semiring.mul_one] using Db t i 0⟩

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
