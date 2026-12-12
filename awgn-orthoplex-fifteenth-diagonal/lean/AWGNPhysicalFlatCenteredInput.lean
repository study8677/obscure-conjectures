import AWGNPhysicalFlatCenteredGroup
import AWGNEighthTwoMacroCompactDispatch

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates)
open AwgnFieldToolkit (le_of_lt)

inductive PhysicalFlatCenteredInput {m n d : Nat}
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m)
    (good : CentroidBlock m→Prop) (s : Nat→R) (K H Q S G : R)
    (fr : PhysicalMixedFrameTail Z W o good s K H Q S G) (v : CentroidBlock m→Fin d→R) :
    (a : Nat)→(Fin (a+1)→CentroidBlock m)→Type where
  | covering {a : Nat} {A : Fin (a+1)→CentroidBlock m}
      (p : SimplexCompactCovering W W0 Z o good A s K S v id)
      (r : CenteredSimplexPhysicalRates W W0 Z o good A s K H Q S G fr v p)
      (z : p.weight=0) (ag : ∀ i,good (A i)) (ai : Function.Injective A) (K0 : 0≤K) :
      PhysicalFlatCenteredInput W W0 Z o good s K H Q S G fr v a A
  | guard (D : CentroidBlock m) (dg : good D)
      (zero : RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) 0)
      (raw : ∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j))
      (proj : ∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*
        orthogonalResidual (W t) (fr.2.2.2.2.2.2.2.1 t) (Z t D) j) (v D j)) :
      PhysicalFlatCenteredInput W W0 Z o good s K H Q S G fr v 0 (fun _=>D)

namespace PhysicalFlatCenteredInput
variable {m n d : Nat}
    {W : Nat→Fin n→Fin d→R} {W0 : Fin n→Fin d→R}
    {Z : Nat→CentroidBlock m→Fin d→R} {o : Fin n→CentroidBlock m}
    {good : CentroidBlock m→Prop} {s : Nat→R} {K H Q S G : R}
    {fr : PhysicalMixedFrameTail Z W o good s K H Q S G} {v : CentroidBlock m→Fin d→R}

noncomputable def prepare {a : Nat} {A : Fin (a+1)→CentroidBlock m} :
    PhysicalFlatCenteredInput W W0 Z o good s K H Q S G fr v a A →
    PhysicalFlatCenteredGroup W Z o good A s K H Q S G fr v
  | .covering p r z ag ai K0 => .ofCovering p r z ag ai K0
  | .guard D dg gz rw pr => .ofSingleton D dg gz rw pr

def castRank {a b : Nat} (e : a=b) {A : Fin (a+1)→CentroidBlock m}
    (p : PhysicalFlatCenteredInput W W0 Z o good s K H Q S G fr v a A) :
    PhysicalFlatCenteredInput W W0 Z o good s K H Q S G fr v b
      (fun j=>A (Fin.cast (congrArg (fun n=>n+1) e.symm) j)) := by
  subst b
  exact p

theorem castRank_head {a b : Nat} (e : a=b) {A : Fin (a+1)→CentroidBlock m}
    (p : PhysicalFlatCenteredInput W W0 Z o good s K H Q S G fr v a A) :
    (p.castRank e).prepare.head=p.prepare.head := by
  subst b
  rfl

theorem singleton_coordinates (x : Fin d→R) :
    coordinates (fun _ : Fin 1=>x) (fun _=>1)=x := by
  funext j
  simp only [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,
    AwgnFieldToolkit.add_zero,Lean.Grind.Semiring.one_mul]

set_option maxHeartbeats 9000000 in
theorem relative_cross {a b : Nat} {A : Fin (a+1)→CentroidBlock m} {B : Fin (b+1)→CentroidBlock m}
    (p : PhysicalFlatCenteredInput W W0 Z o good s K H Q S G fr v a A)
    (q : PhysicalFlatCenteredInput W W0 Z o good s K H Q S G fr v b B)
    (dis : ∀ i j,A i≠B j) :
    let U := fun t=>coordinates (fun i=>Z t (A i)) (p.prepare.α t)
    let V := fun t=>coordinates (fun j=>Z t (B j)) (q.prepare.α t)
    RelativeScoreTail (fun t=>dot (U t) (V t)) (fun t=>dot (p.prepare.own t) (q.prepare.own t)) K := by
  cases p with
  | covering pa ra za ag ai K0 =>
    cases q with
    | covering pb rb zb bg bi _ =>
      exact covering_simplex_relative_cross pa pb bg (fun j i=>Ne.symm (dis i j)) fr.2.1
    | guard D dg gz rw pr =>
      simpa only [prepare,PhysicalFlatCenteredGroup.ofSingleton,PhysicalFlatCenteredGroup.ofCovering,singleton_coordinates,id] using
        covering_simplex_external_relative pa D dg (fun i=>Ne.symm (dis i 0))
  | guard D dg gz rw pr =>
    cases q with
    | covering pb rb zb bg bi _ =>
      have rel := covering_simplex_external_relative pb D dg (fun i=>dis 0 i)
      have rev := relative_score_tail_swap _ _ _ _ _ rel
      simpa only [prepare,PhysicalFlatCenteredGroup.ofSingleton,PhysicalFlatCenteredGroup.ofCovering,singleton_coordinates,id] using rev
    | guard B bg bz bw bp =>
      have cap t : dot (Z t D) (Z t B)≤K :=
        fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ _ _ dg bg (dis 0 0)
      have rel : RelativeScoreTail (fun t=>dot (Z t D) (Z t B)) (fun t=>dot (Z t D) (Z t B)) K :=
        ⟨cap,(fun _=>0),(fun _=>0),(fun _=>AwgnFieldToolkit.le_refl),(fun _=>AwgnFieldToolkit.le_refl),
          limit_const 0,limit_const 0,(fun t=>by unfold realAbs; split <;> grind only)⟩
      simpa only [prepare,PhysicalFlatCenteredGroup.ofSingleton,PhysicalFlatCenteredGroup.ofCovering,singleton_coordinates,id] using rel

end PhysicalFlatCenteredInput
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
