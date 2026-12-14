import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow466
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof466 : fastRootRowOK 466 cuts466=true := by decide +kernel
theorem derivedNumericRowProof466 : rootRowOK 466 cuts466=true :=
  (fast_root_rows_eq 466 cuts466) ▸ fastNumericRowProof466
def fastNumericRow466 : CheckedRow := ⟨certified466,derivedNumericRowProof466⟩
end Recovery1155
