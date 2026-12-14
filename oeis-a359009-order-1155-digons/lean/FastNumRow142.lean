import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow142
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof142 : fastRootRowOK 142 cuts142=true := by decide +kernel
theorem derivedNumericRowProof142 : rootRowOK 142 cuts142=true :=
  (fast_root_rows_eq 142 cuts142) ▸ fastNumericRowProof142
def fastNumericRow142 : CheckedRow := ⟨certified142,derivedNumericRowProof142⟩
end Recovery1155
