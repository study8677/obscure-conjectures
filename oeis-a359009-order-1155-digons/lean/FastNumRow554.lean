import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow554
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof554 : fastRootRowOK 554 cuts554=true := by decide +kernel
theorem derivedNumericRowProof554 : rootRowOK 554 cuts554=true :=
  (fast_root_rows_eq 554 cuts554) ▸ fastNumericRowProof554
def fastNumericRow554 : CheckedRow := ⟨certified554,derivedNumericRowProof554⟩
end Recovery1155
