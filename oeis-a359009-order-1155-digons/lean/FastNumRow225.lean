import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow225
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof225 : fastRootRowOK 225 cuts225=true := by decide +kernel
theorem derivedNumericRowProof225 : rootRowOK 225 cuts225=true :=
  (fast_root_rows_eq 225 cuts225) ▸ fastNumericRowProof225
def fastNumericRow225 : CheckedRow := ⟨certified225,derivedNumericRowProof225⟩
end Recovery1155
