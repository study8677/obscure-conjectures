import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow338
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof338 : fastRootRowOK 338 cuts338=true := by decide +kernel
theorem derivedNumericRowProof338 : rootRowOK 338 cuts338=true :=
  (fast_root_rows_eq 338 cuts338) ▸ fastNumericRowProof338
def fastNumericRow338 : CheckedRow := ⟨certified338,derivedNumericRowProof338⟩
end Recovery1155
