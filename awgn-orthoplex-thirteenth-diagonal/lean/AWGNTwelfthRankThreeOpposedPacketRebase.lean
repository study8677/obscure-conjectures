import AWGNPreparedBlockFromFixedProbeTail
import AWGNTwelfthRankThreeOpposedTwoGuardPacket

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnBisection (StrictSteps)

def RankThreeOpposedTwoGuardPacket.along {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h} {i j : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    {P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+6)→R} {H : TenthOpposedInitialBlendSixResidual B i j P y} {I : Fin 1→Fin B.q}
    (Q : RankThreeOpposedTwoGuardPacket H I) (η : Nat→Nat) (hs : StrictSteps η) :
    RankThreeOpposedTwoGuardPacket H I where
  σ := fun t=>Q.σ (η t)
  ss := strict_steps_compose_sequences Q.σ η Q.ss hs
  head := Q.head.alongPreparedFamily η hs
  Ω := Q.Ω
  x := Q.x
  mass := Q.mass
  wL := limit_along_strict_steps _ _ Q.wL η hs
  xL := fun j=>limit_along_strict_steps _ _ (Q.xL j) η hs
  xG := fun j=>limit_along_strict_steps _ _ (Q.xG j) η hs
  xW := Q.xW
  xE := Q.xE
  xD := Q.xD
  xB := Q.xB

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
