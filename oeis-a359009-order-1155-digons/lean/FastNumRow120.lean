import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow120
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof120 : fastRootRowOK 120 cuts120=true := by decide +kernel
theorem derivedNumericRowProof120 : rootRowOK 120 cuts120=true :=
  (fast_root_rows_eq 120 cuts120) ▸ fastNumericRowProof120
def fastNumericRow120 : CheckedRow := ⟨certified120,derivedNumericRowProof120⟩
end Recovery1155
