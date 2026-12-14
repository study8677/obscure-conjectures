import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow038
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof038 : fastRootRowOK 38 cuts038=true := by decide +kernel
theorem derivedNumericRowProof038 : rootRowOK 38 cuts038=true :=
  (fast_root_rows_eq 38 cuts038) ▸ fastNumericRowProof038
def fastNumericRow038 : CheckedRow := ⟨certified038,derivedNumericRowProof038⟩
end Recovery1155
