import AWGNTenthActualPairTriangleTwoRegularBegin
import AWGNInitialSimplexProbeCalibration

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)

set_option maxHeartbeats 9000000 in
theorem PairTriangleTwoRegularDivergentPacket.centered_rates {m n f : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+5)→R}
    {L : PairTriangleTwoRegularLabels base ω v} {F : Fin f→CentroidBlock m} {y : Fin f→Fin (n+5)→R}
    {Z : Nat→CentroidBlock m→Fin (n+5)→R} {s : Nat→R} {K : R}
    (P : PairTriangleTwoRegularDivergentPacket base ω v L F y Z s K)
    (mass : ∀ D∈base,ω D+coordSize (v D)=1)
    (i : Fin 2) (wz : (P.pk i).weight=0) :
    Nonempty (CenteredSimplexPhysicalRates P.W P.W0 Z P.o (fun D=>D∈base) (L.A i)
      s K P.H P.Q P.Sa P.Ga P.frame v (P.pk i)) := by
  revert wz
  refine Fin.cases (motive:=fun i=>(P.pk i).weight=0→
    Nonempty (CenteredSimplexPhysicalRates P.W P.W0 Z P.o (fun D=>D∈base) (L.A i)
      s K P.H P.Q P.Sa P.Ga P.frame v (P.pk i))) ?_ ?_ i
  · rw [P.pke]
    intro z
    have ep : 0<dot (v (L.A 0 (0:Fin 2))) (v (L.A 0 (0:Fin 2))) := by
      apply centroid_heavy_self_positive
      have H := mass _ (L.am 0 (0:Fin 2))
      rwa [L.az 0 (0:Fin 2),AwgnFieldToolkit.zero_add] at H
    exact physical_divergent_pair_centered_rates_five P.W P.W0 P.WL Z P.o (fun D=>D∈base)
      (L.A 0) (L.am 0) s K P.H P.Q P.Sa P.Ga P.frame v P.pp z P.c P.cp P.op ep
      (fun j=>P.iv _ (L.am 0 j))
  · intro j
    obtain rfl : j=0 := Subsingleton.elim _ _
    change (P.pk 1).weight=0→Nonempty (CenteredSimplexPhysicalRates P.W P.W0 Z P.o (fun D=>D∈base)
      (L.A 1) s K P.H P.Q P.Sa P.Ga P.frame v (P.pk 1))
    rw [P.pte]
    intro z
    exact physical_divergent_density_simplex_centered_rates P.W P.W0 P.WL Z P.o (fun D=>D∈base)
      (L.A 1) (L.am 1) s K P.H P.Q P.Sa P.Ga P.frame v P.pt z P.lam (L.l 1) P.den
      (L.lp 1) (L.lm 1) (L.lz 1) P.lamP P.denP P.lamL P.dense (fun j=>P.iv _ (L.am 1 j))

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
