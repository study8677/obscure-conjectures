import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow474
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof474 : fastRootRowOK 474 cuts474=true := by decide +kernel
theorem derivedNumericRowProof474 : rootRowOK 474 cuts474=true :=
  (fast_root_rows_eq 474 cuts474) ▸ fastNumericRowProof474
def fastNumericRow474 : CheckedRow := ⟨certified474,derivedNumericRowProof474⟩
end Recovery1155
