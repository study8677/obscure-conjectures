import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow434
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof434 : fastRootRowOK 434 cuts434=true := by decide +kernel
theorem derivedNumericRowProof434 : rootRowOK 434 cuts434=true :=
  (fast_root_rows_eq 434 cuts434) ▸ fastNumericRowProof434
def fastNumericRow434 : CheckedRow := ⟨certified434,derivedNumericRowProof434⟩
end Recovery1155
