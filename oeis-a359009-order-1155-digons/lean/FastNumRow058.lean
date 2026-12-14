import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow058
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof058 : fastRootRowOK 58 cuts058=true := by decide +kernel
theorem derivedNumericRowProof058 : rootRowOK 58 cuts058=true :=
  (fast_root_rows_eq 58 cuts058) ▸ fastNumericRowProof058
def fastNumericRow058 : CheckedRow := ⟨certified058,derivedNumericRowProof058⟩
end Recovery1155
