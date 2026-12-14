import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow235
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof235 : fastRootRowOK 235 cuts235=true := by decide +kernel
theorem derivedNumericRowProof235 : rootRowOK 235 cuts235=true :=
  (fast_root_rows_eq 235 cuts235) ▸ fastNumericRowProof235
def fastNumericRow235 : CheckedRow := ⟨certified235,derivedNumericRowProof235⟩
end Recovery1155
