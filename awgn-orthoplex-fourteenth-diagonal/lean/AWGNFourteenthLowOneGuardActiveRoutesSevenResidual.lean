import AWGNFourteenthLowGuardedGlobalSupportSevenResidual
import AWGNFourteenthOpposedMacrosAnyGuardsSevenResidual
import AWGNFourteenthLowOneGuardFullPositiveSevenResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)

private theorem normalize_triple_relationSevenResidual (a b c x y z : R) (ap : 0<a)
    (zero : a*x+b*y+c*z=0) : x+(b/a)*y+(c/a)*z=0 := by
  have an : a≠0 := by grind only
  have E := AwgnFieldToolkit.div_mul_cancel (a:=b) an
  have F := AwgnFieldToolkit.div_mul_cancel (a:=c) an
  have G := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) an
  have H : (x+(b/a)*y+(c/a)*z)*a=0 := by grind only
  have I := congrArg (fun a':R=>a'*(1/a)) H
  grind only

private theorem guarded_zero_divSevenResidual (a : R) (an : 0<a) : (0:R)/a=0 := by
  have ne : a≠0 := by grind only
  have h := AwgnFieldToolkit.div_mul_cancel (a:=(0:R)) ne
  have g := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) ne
  have k := congrArg (fun x:R=>x*(1/a)) h
  grind only

set_option maxHeartbeats 19000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.one_guard_active_routes {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (hq : B.q=2) (hb : B.b=1) (small : h≤8)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (dep : B.dependent P) (ex : ¬B.one_guard_full_positive P) (K0 : 0≤K) (sp : ∀ t,0<s t)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    OneMacroTerminalSevenResidual base Z B.F (f+h-7) ∨
      ∃ (i j : Fin B.q) (d : Fin B.b),i≠j ∧ (P.cov i).pk.weight=0 ∧
        ∃ r:R,0<r ∧ ∀ u,(P.cov i).pk.val u+r*v (B.D d) u=0 := by
  classical
  obtain ⟨g,a,g0,a0,apos,aw,rel⟩ := B.guarded_global_active_support P dep
  let i := Fin.cast hq.symm (0:Fin 2)
  let j := Fin.cast hq.symm (1:Fin 2)
  let d := Fin.cast hb.symm (0:Fin 1)
  let p := fun u=>(P.cov u).pk
  let x := (p i).val
  let y' := (p j).val
  let v' := v (B.D d)
  have ij : i≠j := fun e=>(by decide : (0:Fin 2)≠1) (Fin.ext (congrArg (fun u : Fin B.q=>u.val) e))
  have cov k : k=i ∨ k=j := by
    have H := (Fin.cast hq k).isLt
    by_cases p : k.val=0
    · exact Or.inl (Fin.ext p)
    · exact Or.inr (Fin.ext (by change k.val=1; change k.val<2 at H;omega))
  have Eq u : a i*x u+a j*y' u+g d*v' u=0 := by
    have A : coordinates (fun i=>(p i).val) a u=a i*x u+a j*y' u := by
      change finSum (fun t=>a t*(p t).val u)=_
      rw [←cast_fin_sum hq.symm]
      rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,
        AwgnFieldToolkit.add_zero]
      rfl
    have G : coordinates (fun i=>v (B.D i)) g u=g d*v' u := by
      change finSum (fun t=>g t*v (B.D t) u)=_
      rw [←cast_fin_sum hb.symm,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,
        AwgnFieldToolkit.add_zero]
    have rr := rel u
    rw [G,A] at rr
    grind only
  have nzI (ai : 0<a i) (aj : a j=0) : 0<g d := by
    apply Classical.byContradiction
    intro no
    have M := g0 d
    have gz : g d=0 := by grind only
    obtain ⟨u,nu⟩ := physical_covering_val_nonzero_of_weight_zero (p i) (aw i ai)
    have H := Eq u
    rw [aj,gz,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero,AwgnFieldToolkit.add_zero] at H
    change x u≠0 at nu
    grind only
  have nzJ (aj : 0<a j) (ai : a i=0) : 0<g d := by
    apply Classical.byContradiction
    intro no
    have M := g0 d
    have gz : g d=0 := by grind only
    obtain ⟨u,nu⟩ := physical_covering_val_nonzero_of_weight_zero (p j) (aw j aj)
    have H := Eq u
    rw [ai,gz,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_add,AwgnFieldToolkit.add_zero] at H
    change y' u≠0 at nu
    grind only
  by_cases ai : 0<a i
  · by_cases aj : 0<a j
    · let r := a j/a i
      have rp := (dual_positive_quantities_nonzero _ _ aj ai).2.2.2
      by_cases gpos : 0<g d
      · exact False.elim (ex ⟨hb,i,j,d,ij,aw i ai,aw j aj,r,g d/a i,rp,
          (dual_positive_quantities_nonzero _ _ gpos ai).2.2.2,
          fun u=>normalize_triple_relationSevenResidual _ _ _ _ _ _ ai (Eq u)⟩)
      · have gz : g d=0 := by have G:=g0 d;grind only
        have opp u : x u+r*y' u=0 := by
          have H := normalize_triple_relationSevenResidual _ _ _ _ _ _ ai (Eq u)
          rw [gz,guarded_zero_divSevenResidual _ ai,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero] at H
          exact H
        exact Or.inl (B.opposed_macros_any_guards_terminal hq small P i j ij (aw i ai) (aw j aj) r rp opp K0 sp y yl)
    · have az : a j=0 := by have A:=a0 j;grind only
      have G := nzI ai az
      refine Or.inr ⟨i,j,d,ij,aw i ai,g d/a i,(dual_positive_quantities_nonzero _ _ G ai).2.2.2,?_⟩
      intro u
      have H := normalize_triple_relationSevenResidual _ _ _ _ _ _ ai (Eq u)
      rwa [az,guarded_zero_divSevenResidual _ ai,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero] at H
  · have az : a i=0 := by have A:=a0 i;grind only
    obtain ⟨k,kp⟩ := apos
    have aj : 0<a j := by
      rcases cov k with h|h
      · rw [h] at kp;exact False.elim (ai kp)
      · rwa [h] at kp
    have G := nzJ aj az
    refine Or.inr ⟨j,i,d,Ne.symm ij,aw j aj,g d/a j,(dual_positive_quantities_nonzero _ _ G aj).2.2.2,?_⟩
    intro u
    have H : a j*y' u+(0:R)*x u+g d*v' u=0 := by have L:=Eq u;rw [az] at L;grind only
    have E := normalize_triple_relationSevenResidual _ _ _ _ _ _ aj H
    rwa [guarded_zero_divSevenResidual _ aj,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero] at E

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
