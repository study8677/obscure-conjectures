import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow408
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof408 : fastRootRowOK 408 cuts408=true := by decide +kernel
theorem derivedNumericRowProof408 : rootRowOK 408 cuts408=true :=
  (fast_root_rows_eq 408 cuts408) ▸ fastNumericRowProof408
def fastNumericRow408 : CheckedRow := ⟨certified408,derivedNumericRowProof408⟩
end Recovery1155
