import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow014
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof014 : fastRootRowOK 14 cuts014=true := by decide +kernel
theorem derivedNumericRowProof014 : rootRowOK 14 cuts014=true :=
  (fast_root_rows_eq 14 cuts014) ▸ fastNumericRowProof014
def fastNumericRow014 : CheckedRow := ⟨certified014,derivedNumericRowProof014⟩
end Recovery1155
