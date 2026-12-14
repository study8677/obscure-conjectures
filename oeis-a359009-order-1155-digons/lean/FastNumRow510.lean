import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow510
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof510 : fastRootRowOK 510 cuts510=true := by decide +kernel
theorem derivedNumericRowProof510 : rootRowOK 510 cuts510=true :=
  (fast_root_rows_eq 510 cuts510) ▸ fastNumericRowProof510
def fastNumericRow510 : CheckedRow := ⟨certified510,derivedNumericRowProof510⟩
end Recovery1155
