import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow274
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof274 : fastRootRowOK 274 cuts274=true := by decide +kernel
theorem derivedNumericRowProof274 : rootRowOK 274 cuts274=true :=
  (fast_root_rows_eq 274 cuts274) ▸ fastNumericRowProof274
def fastNumericRow274 : CheckedRow := ⟨certified274,derivedNumericRowProof274⟩
end Recovery1155
