import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow045
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof045 : fastRootRowOK 45 cuts045=true := by decide +kernel
theorem derivedNumericRowProof045 : rootRowOK 45 cuts045=true :=
  (fast_root_rows_eq 45 cuts045) ▸ fastNumericRowProof045
def fastNumericRow045 : CheckedRow := ⟨certified045,derivedNumericRowProof045⟩
end Recovery1155
