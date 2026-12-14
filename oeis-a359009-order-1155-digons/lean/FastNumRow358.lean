import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow358
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof358 : fastRootRowOK 358 cuts358=true := by decide +kernel
theorem derivedNumericRowProof358 : rootRowOK 358 cuts358=true :=
  (fast_root_rows_eq 358 cuts358) ▸ fastNumericRowProof358
def fastNumericRow358 : CheckedRow := ⟨certified358,derivedNumericRowProof358⟩
end Recovery1155
