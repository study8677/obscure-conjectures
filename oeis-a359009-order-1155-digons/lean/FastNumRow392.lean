import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow392
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof392 : fastRootRowOK 392 cuts392=true := by decide +kernel
theorem derivedNumericRowProof392 : rootRowOK 392 cuts392=true :=
  (fast_root_rows_eq 392 cuts392) ▸ fastNumericRowProof392
def fastNumericRow392 : CheckedRow := ⟨certified392,derivedNumericRowProof392⟩
end Recovery1155
