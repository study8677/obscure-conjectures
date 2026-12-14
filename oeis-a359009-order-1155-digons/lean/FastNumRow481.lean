import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow481
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof481 : fastRootRowOK 481 cuts481=true := by decide +kernel
theorem derivedNumericRowProof481 : rootRowOK 481 cuts481=true :=
  (fast_root_rows_eq 481 cuts481) ▸ fastNumericRowProof481
def fastNumericRow481 : CheckedRow := ⟨certified481,derivedNumericRowProof481⟩
end Recovery1155
