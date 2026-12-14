import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow536
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof536 : fastRootRowOK 536 cuts536=true := by decide +kernel
theorem derivedNumericRowProof536 : rootRowOK 536 cuts536=true :=
  (fast_root_rows_eq 536 cuts536) ▸ fastNumericRowProof536
def fastNumericRow536 : CheckedRow := ⟨certified536,derivedNumericRowProof536⟩
end Recovery1155
