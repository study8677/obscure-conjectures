import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow217
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof217 : fastRootRowOK 217 cuts217=true := by decide +kernel
theorem derivedNumericRowProof217 : rootRowOK 217 cuts217=true :=
  (fast_root_rows_eq 217 cuts217) ▸ fastNumericRowProof217
def fastNumericRow217 : CheckedRow := ⟨certified217,derivedNumericRowProof217⟩
end Recovery1155
