import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow141
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof141 : fastRootRowOK 141 cuts141=true := by decide +kernel
theorem derivedNumericRowProof141 : rootRowOK 141 cuts141=true :=
  (fast_root_rows_eq 141 cuts141) ▸ fastNumericRowProof141
def fastNumericRow141 : CheckedRow := ⟨certified141,derivedNumericRowProof141⟩
end Recovery1155
