import AWGNEighthPhysicalTwoPairsExteriorCovering
import AWGNExteriorSelectedMacroRelativeTransfer

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot CoordinateIndependent coordinates)

theorem exterior_covering_packet_forget_coverage {m n d : Nat}
    (W : Nat→Fin n→Fin d→R) (Z : Nat→CentroidBlock m→Fin d→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop) (A : Fin 2→CentroidBlock m)
    (α : Nat→Fin 2→R) (s u : Nat→R) (K M : R) (q : Fin d→R) (QB : Nat→Fin d→R)
    (P : ExteriorPairCoveringProjectedPacket W Z o good A α s u K M q QB) :
    ExteriorPairProjectedPacket W Z o good A α s u K M q QB := by
  obtain ⟨w,p,e,a,⟨n,idx,r,h,ow,_,eq⟩⟩ := P
  exact ⟨w,p,e,a,⟨n,idx,r,h,ow,eq⟩⟩

theorem exterior_covering_full_macro_compact_limit {m n d : Nat}
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : Fin 2→CentroidBlock m) (α : Nat→Fin 2→R) (s u : Nat→R) (K H Q S G L : R)
    (v : Fin d→R) (P : Nat→Fin d→R) (vn : ∀ i,dot (W0 i) v=0)
    (pack : ExteriorPairCoveringProjectedPacket W Z o good A α s u K L v P)
    (frame : PhysicalMixedFrameTail Z W o good s K H Q S G) :
    let hW := frame.2.2.2.2.2.2.2.1
    let U := fun t=>coordinates (fun i=>Z t (A i)) (α t)
    ∀ j,RealConverges (fun t=>u t*orthogonalResidual (W t) (hW t) (U t) j) (v j) :=
  exterior_pair_projected_full_normal_limit W W0 WL Z o good A α s u K H Q S G L v P vn
    (exterior_covering_packet_forget_coverage W Z o good A α s u K L v P pack) frame

theorem raw_normal_compact_limit_preserved {n d : Nat}
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R) (h : ∀ t,CoordinateIndependent (W t))
    (h0 : CoordinateIndependent W0) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (X : Nat→Fin d→R) (u : Nat→R) (x : Fin d→R)
    (xn : ∀ i,dot (W0 i) x=0) (xL : ∀ j,RealConverges (fun t=>u t*X t j) (x j)) :
    ∀ j,RealConverges (fun t=>u t*orthogonalResidual (W t) (h t) (X t) j) (x j) := by
  intro j
  have C := moving_residual_limit W W0 (fun t j=>u t*X t j) x h0 WL xL xn j
  have E : (fun t=>movingResidual W (fun t j=>u t*X t j) t j)=
      (fun t=>u t*orthogonalResidual (W t) (h t) (X t) j) := by
    funext t
    rw [moving_residual_eq_registered W _ t (h t),fixed_frame_residual_scale]
  rwa [E] at C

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
