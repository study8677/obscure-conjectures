import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow161
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof161 : fastRootRowOK 161 cuts161=true := by decide +kernel
theorem derivedNumericRowProof161 : rootRowOK 161 cuts161=true :=
  (fast_root_rows_eq 161 cuts161) ▸ fastNumericRowProof161
def fastNumericRow161 : CheckedRow := ⟨certified161,derivedNumericRowProof161⟩
end Recovery1155
