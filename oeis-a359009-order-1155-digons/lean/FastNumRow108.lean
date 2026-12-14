import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow108
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof108 : fastRootRowOK 108 cuts108=true := by decide +kernel
theorem derivedNumericRowProof108 : rootRowOK 108 cuts108=true :=
  (fast_root_rows_eq 108 cuts108) ▸ fastNumericRowProof108
def fastNumericRow108 : CheckedRow := ⟨certified108,derivedNumericRowProof108⟩
end Recovery1155
