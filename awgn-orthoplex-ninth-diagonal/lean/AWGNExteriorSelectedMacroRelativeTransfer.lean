import AWGNEighthPhysicalTwoPairsExteriorRich
import AWGNFiniteWeightedRelativeScores
import AWGNFourInteriorUnionFrame

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates dot_coordinates finSum CoordinateIndependent)

theorem exterior_pair_projected_convex_receiver {m n d sN : Nat}
    (W : Nat→Fin n→Fin d→R) (Z : Nat→CentroidBlock m→Fin d→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop) (A : Fin 2→CentroidBlock m)
    (α : Nat→Fin 2→R) (s w : Nat→R) (K L : R) (p : Fin d→R) (P : Nat→Fin d→R)
    (pack : ExteriorPairProjectedPacket W Z o good A α s w K L p P)
    (D : Fin sN→CentroidBlock m) (dg : ∀ i,good (D i)) (dif : ∀ i j,D i≠A j)
    (Θ : Nat→Fin sN→R) (θ0 : ∀ t i,0≤Θ t i) (θm : ∀ t,finSum (Θ t)=1) :
    let U := fun t=>coordinates (fun i=>Z t (A i)) (α t)
    let V := fun t=>coordinates (fun i=>Z t (D i)) (Θ t)
    RelativeScoreTail (fun t=>dot (U t) (V t)) (fun t=>dot (P t) (V t)) K := by
  intro U V
  have RS := relative_score_tail_finite_convex_sum
    (fun t i=>dot (U t) (Z t (D i))) (fun t i=>dot (P t) (Z t (D i))) Θ K θ0 θm
    (fun i=>pack.2.2.1 _ (dg i) (dif i))
  simpa only [V,dot_coordinates] using RS

theorem exterior_pair_projected_full_normal_limit {m n d : Nat}
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : Fin 2→CentroidBlock m) (α : Nat→Fin 2→R) (s w : Nat→R) (K H Q S G L : R)
    (p : Fin d→R) (P : Nat→Fin d→R)
    (pn : ∀ i,dot (W0 i) p=0)
    (pack : ExteriorPairProjectedPacket W Z o good A α s w K L p P)
    (frame : PhysicalMixedFrameTail Z W o good s K H Q S G) :
    let hW := frame.2.2.2.2.2.2.2.1
    let U := fun t=>coordinates (fun i=>Z t (A i)) (α t)
    ∀ j,RealConverges (fun t=>w t*orthogonalResidual (W t) (hW t) (U t) j) (p j) := by
  intro hW U
  obtain ⟨r,idx,ro,hw,_,h⟩ := pack.2.2.2.2
  exact (physical_union_normalized_limits W W0 WL Z o good s K H Q S G frame idx
    (fun i=>i) (fun i j h=>h) (fun i=>⟨idx i,rfl⟩) hw hW U w p pn
    (fun j=>by simpa only [h] using pack.1 j)).1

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
