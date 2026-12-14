import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow122
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof122 : fastRootRowOK 122 cuts122=true := by decide +kernel
theorem derivedNumericRowProof122 : rootRowOK 122 cuts122=true :=
  (fast_root_rows_eq 122 cuts122) ▸ fastNumericRowProof122
def fastNumericRow122 : CheckedRow := ⟨certified122,derivedNumericRowProof122⟩
end Recovery1155
