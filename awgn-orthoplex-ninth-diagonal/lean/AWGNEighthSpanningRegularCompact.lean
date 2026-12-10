import AWGNNegativeConeSupport
import AWGNFixedNormalCompressionGeneral
import AWGNEighthTwoPlaneSelector

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)

set_option maxHeartbeats 1900000 in
/-- A bounded merged site plus finite receiver sites form a complete
nonnegative limiting clique if a spanning regular normal frame is polar
to their limiting projections. -/
theorem bounded_macro_spanning_regular_clique {n d k : Nat}
    (Head : Fin n→Fin (n+d)→R) (HI : CoordinateIndependent Head)
    (V : Fin d→Fin (n+d)→R) (VI : CoordinateIndependent V)
    (Vn : ∀ i j,dot (Head i) (V j)=0)
    (off : ∀ i j,i≠j→dot (V i) (V j)≤0)
    (M : Nat→Fin (k+1)→Fin (n+d)→R) (z : Fin (k+1)→Fin (n+d)→R)
    (Zn : ∀ i j,dot (Head i) (z j)=0)
    (pol : ∀ i j,dot (V i) (z j)≤0)
    (lim : ∀ i j,i≠j→RealConverges (fun t=>dot (M t i) (M t j)) (dot (z i) (z j))) :
    HasTargetDotEdges (k+1) M := by
  obtain ⟨Q,gram,ind⟩ := fixed_normal_subspace_dot_compression Head HI
  have VI' := ind V (fun i j=>Vn j i) VI
  have result := polar_projection_compress_dominance (p:=d) (d:=0)
    (fun i=>Q (V i)) VI'
    (fun i j ne=>by rw [gram (V i) (V j) (fun t=>Vn t i)];exact off i j ne)
    (fun j=>Q (z j))
    (fun i j=>by rw [gram (V i) (z j) (fun t=>Vn t i)];exact pol i j)
  obtain ⟨y,dy⟩ := result
  have H := target_dot_edges_of_compression M y (fun e=>dot (z e.1) (z e.2)) lim
    (fun i j _=>by
      have h:=dy i j
      rwa [gram (z i) (z j) (fun t=>Zn t i)] at h)
  simpa only [Nat.sub_zero] using H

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
