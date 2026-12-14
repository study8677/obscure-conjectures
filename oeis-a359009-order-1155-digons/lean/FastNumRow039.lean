import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow039
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof039 : fastRootRowOK 39 cuts039=true := by decide +kernel
theorem derivedNumericRowProof039 : rootRowOK 39 cuts039=true :=
  (fast_root_rows_eq 39 cuts039) ▸ fastNumericRowProof039
def fastNumericRow039 : CheckedRow := ⟨certified039,derivedNumericRowProof039⟩
end Recovery1155
