import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow086
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof086 : fastRootRowOK 86 cuts086=true := by decide +kernel
theorem derivedNumericRowProof086 : rootRowOK 86 cuts086=true :=
  (fast_root_rows_eq 86 cuts086) ▸ fastNumericRowProof086
def fastNumericRow086 : CheckedRow := ⟨certified086,derivedNumericRowProof086⟩
end Recovery1155
