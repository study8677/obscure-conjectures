import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow492
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof492 : fastRootRowOK 492 cuts492=true := by decide +kernel
theorem derivedNumericRowProof492 : rootRowOK 492 cuts492=true :=
  (fast_root_rows_eq 492 cuts492) ▸ fastNumericRowProof492
def fastNumericRow492 : CheckedRow := ⟨certified492,derivedNumericRowProof492⟩
end Recovery1155
