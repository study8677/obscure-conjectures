import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow008
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof008 : fastRootRowOK 8 cuts008=true := by decide +kernel
theorem derivedNumericRowProof008 : rootRowOK 8 cuts008=true :=
  (fast_root_rows_eq 8 cuts008) ▸ fastNumericRowProof008
def fastNumericRow008 : CheckedRow := ⟨certified008,derivedNumericRowProof008⟩
end Recovery1155
