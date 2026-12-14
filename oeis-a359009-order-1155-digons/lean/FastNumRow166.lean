import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow166
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof166 : fastRootRowOK 166 cuts166=true := by decide +kernel
theorem derivedNumericRowProof166 : rootRowOK 166 cuts166=true :=
  (fast_root_rows_eq 166 cuts166) ▸ fastNumericRowProof166
def fastNumericRow166 : CheckedRow := ⟨certified166,derivedNumericRowProof166⟩
end Recovery1155
