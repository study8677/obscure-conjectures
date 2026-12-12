import AWGNAlignedThreeHistoriesLine
import AWGNMovingNormal
import AWGNThreeSimplexesSecondSingletonOnHeadClosed

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent)

theorem zero_on_rank_one_orthogonal_complement {n : Nat}
    (N : Fin n→Fin (n+1)→R) (ni : CoordinateIndependent N)
    (v u : Fin (n+1)→R) (vn : ∃ a,v a≠0) (nv : ∀ a,dot (N a) v=0) (nu : ∀ a,dot (N a) u=0)
    (vu : dot v u=0) : u=(fun _=>0) := by
  obtain ⟨t,eq⟩ := orthogonal_line_spans N ni v u vn nv nu
  have vs : dot v v≠0 := by
    intro h
    obtain ⟨a,ha⟩ := vn
    exact ha (AwgnFieldProjection.dot_self_eq_zero v h a)
  rw [funext eq,dot_scale_right_real] at vu
  have inv := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) vs
  have cc := congrArg (fun k : R=>k*(1/dot v v)) vu
  have t0 : t=0 := by grind only
  funext a
  rw [eq,t0,AwgnFieldToolkit.zero_mul]

theorem ActivatedSimplexGuards.withExactScheduleSix_eq_self {m n d a e : Nat}
    {W : Nat→Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R} {o : Fin n→CentroidBlock m}
    {good : CentroidBlock m→Prop} {s : Nat→R} {K H Q S G : R}
    {fr : PhysicalMixedFrameTail Z W o good s K H Q S G} {A : Fin a→CentroidBlock m} {E : Fin e→Fin d→R}
    (act : ActivatedSimplexGuards W Z o good s K H Q S G fr A E) (σ : Nat→Nat) (eq : ∀ t,act.σ t=σ t) :
    act.withExactScheduleSix σ eq=act := by
  have q : act.σ=σ := funext eq
  subst σ
  cases act
  rfl

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
