import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow196
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof196 : fastRootRowOK 196 cuts196=true := by decide +kernel
theorem derivedNumericRowProof196 : rootRowOK 196 cuts196=true :=
  (fast_root_rows_eq 196 cuts196) ▸ fastNumericRowProof196
def fastNumericRow196 : CheckedRow := ⟨certified196,derivedNumericRowProof196⟩
end Recovery1155
