import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow486
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof486 : fastRootRowOK 486 cuts486=true := by decide +kernel
theorem derivedNumericRowProof486 : rootRowOK 486 cuts486=true :=
  (fast_root_rows_eq 486 cuts486) ▸ fastNumericRowProof486
def fastNumericRow486 : CheckedRow := ⟨certified486,derivedNumericRowProof486⟩
end Recovery1155
