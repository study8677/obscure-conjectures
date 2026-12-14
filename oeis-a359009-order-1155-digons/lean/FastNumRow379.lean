import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow379
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof379 : fastRootRowOK 379 cuts379=true := by decide +kernel
theorem derivedNumericRowProof379 : rootRowOK 379 cuts379=true :=
  (fast_root_rows_eq 379 cuts379) ▸ fastNumericRowProof379
def fastNumericRow379 : CheckedRow := ⟨certified379,derivedNumericRowProof379⟩
end Recovery1155
