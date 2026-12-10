import AWGNPairCoveringSynchronizationFour
import AWGNCompactRankOneFamilyRoutes
import AWGNPhysicalMixedFrameLimitGeometry

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)

theorem covering_pair_external_relative {m n : Nat}
    {W : Nat→Fin n→Fin (n+4)→R} {W0 : Fin n→Fin (n+4)→R}
    {Z : Nat→CentroidBlock m→Fin (n+4)→R} {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {A : Fin 2→CentroidBlock m} {s : Nat→R} {K S : R} {v : CentroidBlock m→Fin (n+4)→R}
    {τ : Nat→Nat} (p : PairCoveringCompactOnFour W W0 Z o good A s K S v τ)
    (D : CentroidBlock m) (dg : good D) (dd : ∀ i,D≠A i) :
    let U := fun t=>coordinates (fun i=>Z (τ t) (A i)) (p.α t)
    let P := fun t=>orthogonalResidual (fun i=>W (τ t) (p.p i)) (p.h t) (U t)
    RelativeScoreTail (fun t=>dot (U t) (Z (τ t) D)) (fun t=>dot (P t) (Z (τ t) D)) K := by
  intro U P
  exact ⟨fun t=>(p.ext t D dg dd).1,p.e,fun _=>0,p.e0,fun _=>AwgnFieldToolkit.le_refl,p.eL,limit_const 0,
    fun t=>by rw [AwgnFieldToolkit.add_zero];exact (p.ext t D dg dd).2⟩

theorem covering_pair_relative_cross {m n : Nat}
    {W : Nat→Fin n→Fin (n+4)→R} {W0 : Fin n→Fin (n+4)→R}
    {Z : Nat→CentroidBlock m→Fin (n+4)→R} {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {A B : Fin 2→CentroidBlock m} {s : Nat→R} {K S : R} {v : CentroidBlock m→Fin (n+4)→R}
    {τ : Nat→Nat} (p : PairCoveringCompactOnFour W W0 Z o good A s K S v τ)
    (q : PairCoveringCompactOnFour W W0 Z o good B s K S v τ)
    (bg : ∀ i,good (B i)) (bd : ∀ i j,B i≠A j) (s0 : ∀ t,0≤s t) :
    let U := fun t=>coordinates (fun i=>Z (τ t) (A i)) (p.α t)
    let P := fun t=>orthogonalResidual (fun i=>W (τ t) (p.p i)) (p.h t) (U t)
    let V := fun t=>coordinates (fun i=>Z (τ t) (B i)) (q.α t)
    let Q := fun t=>orthogonalResidual (fun i=>W (τ t) (q.p i)) (q.h t) (V t)
    RelativeScoreTail (fun t=>dot (U t) (V t)) (fun t=>dot (P t) (Q t)) K := by
  intro U P V Q
  let Y := fun t i=>Z (τ t) (B i)
  let F := fun t i=>W (τ t) (q.p i)
  let c := fun t=>projectionCoefficients (F t) (q.h t) (V t)
  apply two_owner_external_cross_tail U P Y q.α (fun t i=>le_of_lt (q.ap t i)) q.am F c q.loc K S
    p.e (fun t=>s (τ t)) p.b q.coef p.e0 (fun t=>s0 _) p.b0 q.coef0 p.eL p.bL q.coefL
    (fun t i=>(p.ext t _ (bg i) (bd i)).1) (fun t i=>(p.ext t _ (bg i) (bd i)).2) ?_ q.budget
  intro t i
  have H := p.axis t (q.p i) (fun j=>by rw [q.po];exact bd _ j)
  rw [q.po] at H
  rw [dot_comm (P t) (F t i)]
  exact H

theorem relative_score_tail_swap_dot {d : Nat}
    (A B P Q : Nat→Fin d→R) (K : R)
    (H : RelativeScoreTail (fun t=>dot (A t) (B t)) (fun t=>dot (P t) (Q t)) K) :
    RelativeScoreTail (fun t=>dot (B t) (A t)) (fun t=>dot (Q t) (P t)) K := by
  simpa only [dot_comm (B _) (A _),dot_comm (Q _) (P _)] using H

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
