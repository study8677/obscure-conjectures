import AWGNIndependentDivergentCompactTarget

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent)

set_option maxHeartbeats 7500000 in
theorem bounded_compact_drop_with_head_cast {n d h f r : Nat}
    (size : n+(d+h)=r)
    (W : Fin n→Fin r→R) (WI : CoordinateIndependent W)
    (M P : Nat→Fin f→Fin r→R) (Y : Nat→Fin h→Fin r→R)
    (a : Fin f→Fin r→R) (b : Fin h→Fin r→R)
    (w : Nat→Fin f→R) (z : Nat→Fin h→R) (Ω : Fin f→R) (K : R)
    (w0 : ∀ t i,0≤w t i) (z0 : ∀ t i,0≤z t i)
    (Ωp : ∀ i,0<Ω i)
    (wl : ∀ i,RealConverges (fun t=>w t i) (Ω i))
    (zl : ∀ i,RealConverges (fun t=>z t i) 0)
    (al : ∀ i j,RealConverges (fun t=>w t i*P t i j) (a i j))
    (bl : ∀ i j,RealConverges (fun t=>z t i*Y t i j) (b i j))
    (an : ∀ i j,dot (W i) (a j)=0) (bn : ∀ i j,dot (W i) (b j)=0)
    (bi : CoordinateIndependent b)
    (bb : ∀ i j,i≠j→dot (b i) (b j)≤0)
    (relF : ∀ i j,i≠j→RelativeScoreTail (fun t=>dot (M t i) (M t j)) (fun t=>dot (P t i) (P t j)) K)
    (relD : ∀ i j,∃ u : Nat→R,RelativeScoreTail u (fun t=>dot (Y t i) (P t j)) K) :
    HasTargetDotEdges (f-d) M := by
  subst r
  exact bounded_compact_family_drop_independent_divergent W WI M P Y a b w z Ω K w0 z0 Ωp wl zl al bl an bn bi bb relF relD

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
