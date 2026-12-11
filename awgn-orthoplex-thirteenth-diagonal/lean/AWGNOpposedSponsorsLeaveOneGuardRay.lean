import AWGNOpposedHistoricalSponsorsNoReturn
import AWGNFullSpanWithOneGuardRay

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent joinVectors)

set_option maxHeartbeats 12000000 in
theorem opposed_sponsors_leave_one_guard_ray_six {m n a q : Nat}
    (b : Fin q→Nat)
    {W : Nat→Fin n→Fin (n+6)→R} {W0 : Fin n→Fin (n+6)→R}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {s : Nat→R} {K S : R} {A : Fin a→CentroidBlock m} {v : CentroidBlock m→Fin (n+6)→R}
    (p : SimplexCompactCovering W W0 Z o good A s K S v id)
    (E : Fin (n+6)→R) (D : Fin (n+6)→R) (dp : 0<dot D D)
    (family : (i : Fin q)→Fin (b i+1)→Fin (n+6)→R)
    (dW : ∀ i,dot (W0 i) D=0) (de : dot E D=0) (db : ∀ i j,dot (family i j) D=0)
    (span : ∀ x : Fin (n+6)→R,(∀ i,dot (W0 i) x=0)→dot E x=0→
      (∀ i j,dot (family i j) x=0)→dot D x=0→x=(fun _=>0))
    (xW : ∀ i,dot (W0 i) p.val=0) (xB : ∀ i j,dot (family i j) p.val=0) (xD : dot D p.val≤0)
    (sp : ∀ t,0<s t)
    (plus : HistoricalGuardSponsor W Z o good s K S E)
    (minus : HistoricalGuardSponsor W Z o good s K S (fun j=> -E j))
    (dpj : ∀ i j,plus.atoms i≠A j) (dmj : ∀ i j,minus.atoms i≠A j) :
    ∃ c:R,c≤0 ∧ p.val=(fun j=>c*D j) := by
  have pol := simplex_covering_no_return_from_opposed_sponsors p E sp plus minus dpj dmj
  exact full_span_with_one_guard_polar_ray b W0 (fun _ : Fin 1=>E) family D dp dW (fun _=>de) db
    (fun x w e b d=>span x w (e 0) b d) p.val xW (fun _=>pol) xB xD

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
