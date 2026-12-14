import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow296
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof296 : fastRootRowOK 296 cuts296=true := by decide +kernel
theorem derivedNumericRowProof296 : rootRowOK 296 cuts296=true :=
  (fast_root_rows_eq 296 cuts296) ▸ fastNumericRowProof296
def fastNumericRow296 : CheckedRow := ⟨certified296,derivedNumericRowProof296⟩
end Recovery1155
