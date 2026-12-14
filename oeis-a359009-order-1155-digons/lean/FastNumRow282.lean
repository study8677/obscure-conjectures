import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow282
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof282 : fastRootRowOK 282 cuts282=true := by decide +kernel
theorem derivedNumericRowProof282 : rootRowOK 282 cuts282=true :=
  (fast_root_rows_eq 282 cuts282) ▸ fastNumericRowProof282
def fastNumericRow282 : CheckedRow := ⟨certified282,derivedNumericRowProof282⟩
end Recovery1155
