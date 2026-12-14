import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow033
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof033 : fastRootRowOK 33 cuts033=true := by decide +kernel
theorem derivedNumericRowProof033 : rootRowOK 33 cuts033=true :=
  (fast_root_rows_eq 33 cuts033) ▸ fastNumericRowProof033
def fastNumericRow033 : CheckedRow := ⟨certified033,derivedNumericRowProof033⟩
end Recovery1155
