import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow317
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof317 : fastRootRowOK 317 cuts317=true := by decide +kernel
theorem derivedNumericRowProof317 : rootRowOK 317 cuts317=true :=
  (fast_root_rows_eq 317 cuts317) ▸ fastNumericRowProof317
def fastNumericRow317 : CheckedRow := ⟨certified317,derivedNumericRowProof317⟩
end Recovery1155
