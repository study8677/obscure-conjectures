import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow163
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof163 : fastRootRowOK 163 cuts163=true := by decide +kernel
theorem derivedNumericRowProof163 : rootRowOK 163 cuts163=true :=
  (fast_root_rows_eq 163 cuts163) ▸ fastNumericRowProof163
def fastNumericRow163 : CheckedRow := ⟨certified163,derivedNumericRowProof163⟩
end Recovery1155
