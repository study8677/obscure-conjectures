import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow239
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof239 : fastRootRowOK 239 cuts239=true := by decide +kernel
theorem derivedNumericRowProof239 : rootRowOK 239 cuts239=true :=
  (fast_root_rows_eq 239 cuts239) ▸ fastNumericRowProof239
def fastNumericRow239 : CheckedRow := ⟨certified239,derivedNumericRowProof239⟩
end Recovery1155
