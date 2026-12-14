import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow471
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof471 : fastRootRowOK 471 cuts471=true := by decide +kernel
theorem derivedNumericRowProof471 : rootRowOK 471 cuts471=true :=
  (fast_root_rows_eq 471 cuts471) ▸ fastNumericRowProof471
def fastNumericRow471 : CheckedRow := ⟨certified471,derivedNumericRowProof471⟩
end Recovery1155
