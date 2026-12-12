import AWGNTenthTwoPairsThreeRegularFullSupport
import AWGNFullPolarDisjointActiveSupports

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (mul_nonneg le_of_lt)

theorem polar_guard_blocks_every_positive_coordinate {k d : Nat}
    (V : Fin k→Fin d→R) (c : Fin k→R) (x g : Fin d→R)
    (c0 : ∀ i,0≤c i) (gRep : g=(fun j=> -(coordinates V c j)))
    (px : ∀ i,dot (V i) x≤0) (guard : dot x g≤0) :
    ∀ i,0<c i→dot (V i) x=0 := by
  let f := fun i=>c i*(-dot (V i) x)
  have f0 i : 0≤f i := mul_nonneg (c0 i) (by have A:=px i;grind only)
  have C : dot x g=finSum f := by
    rw [dot_comm x g,gRep,negative_frame_dot_eq_sum]
  rw [C] at guard
  intro i cp
  have Z := finite_sum_entry_le f f0 i
  have Z0 := f0 i
  have Q : f i=0 := by grind only
  change c i*(-dot (V i) x)=0 at Q
  have H := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show c i≠0 by grind only)
  have U := congrArg (fun z:R=>z*(1/c i)) Q
  grind only

theorem normalized_macro_guard_annihilates_positive_regular_support {k d : Nat}
    (V : Fin k→Fin d→R) (c : Fin k→R) (x g : Fin d→R)
    (c0 : ∀ i,0≤c i) (gRep : g=(fun j=> -(coordinates V c j))) (px : ∀ i,dot (V i) x≤0)
    (raw : Nat→R) (M P : Nat→Fin d→R) (K Ω : R) (q z : Nat→R)
    (rel : RelativeScoreTail raw (fun t=>dot (M t) (P t)) K)
    (q0 : ∀ t,0≤q t) (z0 : ∀ t,0≤z t)
    (qL : RealConverges q Ω) (zL : RealConverges z 0)
    (xL : ∀ i,RealConverges (fun t=>q t*M t i) (x i))
    (gL : ∀ i,RealConverges (fun t=>z t*P t i) (g i)) :
    ∀ i,0<c i→dot (V i) x=0 := by
  apply polar_guard_blocks_every_positive_coordinate V c x g c0 gRep px
  exact normalized_relative_pair_score_nonpositive raw M P q z K Ω 0 x g rel q0 z0 qL zL
    (by rw [AwgnFieldToolkit.mul_zero]) xL gL

theorem paired_covered_guard_supports_force_zero {n : Nat}
    (W : Fin n→Fin (n+5)→R) (A : Fin 2→Fin (n+5)→R)
    (V : Fin 3→Fin (n+5)→R) (WI : CoordinateIndependent W) (AI : CoordinateIndependent A)
    (VI : CoordinateIndependent V)
    (WA : ∀ i j,dot (W i) (A j)=0) (WV : ∀ i j,dot (W i) (V j)=0)
    (AV : ∀ i j,dot (A i) (V j)=0)
    (c b : Fin 3→R) (b0 : ∀ i,0≤b i)
    (x g : Fin (n+5)→R)
    (gRep : g=(fun j=> -(coordinates V b j)))
    (cover : ∀ i,0<c i ∨ 0<b i)
    (xW : ∀ i,dot (W i) x=0) (xA : ∀ i,dot (A i) x=0)
    (own : ∀ i,0<c i→dot (V i) x=0)
    (px : ∀ i,dot (V i) x≤0) (guard : dot x g≤0) :
    x=(fun _=>0) := by
  apply two_pair_three_polar_full_span W A V WI AI VI WA WV AV x xW xA
  intro i
  rcases cover i with ci|bi
  · exact own i ci
  · exact polar_guard_blocks_every_positive_coordinate V b x g b0 gRep px guard i bi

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
