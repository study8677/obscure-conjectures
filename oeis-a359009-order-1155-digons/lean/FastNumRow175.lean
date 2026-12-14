import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow175
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof175 : fastRootRowOK 175 cuts175=true := by decide +kernel
theorem derivedNumericRowProof175 : rootRowOK 175 cuts175=true :=
  (fast_root_rows_eq 175 cuts175) ▸ fastNumericRowProof175
def fastNumericRow175 : CheckedRow := ⟨certified175,derivedNumericRowProof175⟩
end Recovery1155
