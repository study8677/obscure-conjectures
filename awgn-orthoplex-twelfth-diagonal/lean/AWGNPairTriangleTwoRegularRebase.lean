import AWGNPairTriangleTwoRegularCentered
import AWGNPairTriangleTwoRegularDisjoint

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)
open AwgnBisection (StrictSteps)

def PairTriangleTwoRegularDivergentPacket.along {m n f : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+5)→R}
    {L : PairTriangleTwoRegularLabels base ω v} {F : Fin f→CentroidBlock m} {y : Fin f→Fin (n+5)→R}
    {Z : Nat→CentroidBlock m→Fin (n+5)→R} {s : Nat→R} {K : R}
    (P : PairTriangleTwoRegularDivergentPacket base ω v L F y Z s K) (σ : Nat→Nat) (ss : StrictSteps σ) :
    PairTriangleTwoRegularDivergentPacket base ω v L F y (fun t=>Z (σ t)) (fun t=>s (σ t)) K := by
  let M := fun (u : Nat→R) (a : R) (h : RealConverges u a)=>limit_along_strict_steps u a h σ ss
  refine ⟨(fun t=>P.W (σ t)),P.W0,(fun i j=>M _ _ (P.WL i j)),P.o,P.H,P.Q,P.Sa,P.Ga,
    physical_mixed_frame_along_strict_steps _ _ _ _ _ _ _ _ _ _ σ ss P.frame,
    P.pp.rebase σ ss,P.c,P.cp,P.op,P.pt.rebase σ ss,(fun i=>(P.pk i).rebase σ ss),?_,?_,
    (fun t=>P.lam (σ t)),(fun t=>P.den (σ t)),(fun t=>P.lamP (σ t)),(fun i=>M _ _ (P.lamL i)),
    (fun t=>P.denP (σ t)),(fun t=>P.dense (σ t)),(fun D h=>M _ _ (P.iw D h)),(fun D h j=>M _ _ (P.iv D h j)),
    (fun i j=>M _ _ (P.yf i j)),P.b,P.b0,P.be,P.sep,P.route⟩
  · rw [P.pke];rfl
  · rw [P.pte]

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
