import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow159
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof159 : fastRootRowOK 159 cuts159=true := by decide +kernel
theorem derivedNumericRowProof159 : rootRowOK 159 cuts159=true :=
  (fast_root_rows_eq 159 cuts159) ▸ fastNumericRowProof159
def fastNumericRow159 : CheckedRow := ⟨certified159,derivedNumericRowProof159⟩
end Recovery1155
