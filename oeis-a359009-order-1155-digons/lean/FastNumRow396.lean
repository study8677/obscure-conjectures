import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow396
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof396 : fastRootRowOK 396 cuts396=true := by decide +kernel
theorem derivedNumericRowProof396 : rootRowOK 396 cuts396=true :=
  (fast_root_rows_eq 396 cuts396) ▸ fastNumericRowProof396
def fastNumericRow396 : CheckedRow := ⟨certified396,derivedNumericRowProof396⟩
end Recovery1155
