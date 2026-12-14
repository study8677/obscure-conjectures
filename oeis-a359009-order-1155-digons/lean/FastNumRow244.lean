import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow244
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof244 : fastRootRowOK 244 cuts244=true := by decide +kernel
theorem derivedNumericRowProof244 : rootRowOK 244 cuts244=true :=
  (fast_root_rows_eq 244 cuts244) ▸ fastNumericRowProof244
def fastNumericRow244 : CheckedRow := ⟨certified244,derivedNumericRowProof244⟩
end Recovery1155
