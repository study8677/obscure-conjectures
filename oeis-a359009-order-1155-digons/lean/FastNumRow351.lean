import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow351
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof351 : fastRootRowOK 351 cuts351=true := by decide +kernel
theorem derivedNumericRowProof351 : rootRowOK 351 cuts351=true :=
  (fast_root_rows_eq 351 cuts351) ▸ fastNumericRowProof351
def fastNumericRow351 : CheckedRow := ⟨certified351,derivedNumericRowProof351⟩
end Recovery1155
