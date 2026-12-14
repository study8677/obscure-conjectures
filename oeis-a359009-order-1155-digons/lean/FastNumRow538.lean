import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow538
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof538 : fastRootRowOK 538 cuts538=true := by decide +kernel
theorem derivedNumericRowProof538 : rootRowOK 538 cuts538=true :=
  (fast_root_rows_eq 538 cuts538) ▸ fastNumericRowProof538
def fastNumericRow538 : CheckedRow := ⟨certified538,derivedNumericRowProof538⟩
end Recovery1155
