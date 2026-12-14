import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow512
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof512 : fastRootRowOK 512 cuts512=true := by decide +kernel
theorem derivedNumericRowProof512 : rootRowOK 512 cuts512=true :=
  (fast_root_rows_eq 512 cuts512) ▸ fastNumericRowProof512
def fastNumericRow512 : CheckedRow := ⟨certified512,derivedNumericRowProof512⟩
end Recovery1155
