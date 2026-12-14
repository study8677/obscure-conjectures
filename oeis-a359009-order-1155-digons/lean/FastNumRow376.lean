import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow376
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof376 : fastRootRowOK 376 cuts376=true := by decide +kernel
theorem derivedNumericRowProof376 : rootRowOK 376 cuts376=true :=
  (fast_root_rows_eq 376 cuts376) ▸ fastNumericRowProof376
def fastNumericRow376 : CheckedRow := ⟨certified376,derivedNumericRowProof376⟩
end Recovery1155
