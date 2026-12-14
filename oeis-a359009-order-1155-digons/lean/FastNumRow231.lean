import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow231
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof231 : fastRootRowOK 231 cuts231=true := by decide +kernel
theorem derivedNumericRowProof231 : rootRowOK 231 cuts231=true :=
  (fast_root_rows_eq 231 cuts231) ▸ fastNumericRowProof231
def fastNumericRow231 : CheckedRow := ⟨certified231,derivedNumericRowProof231⟩
end Recovery1155
