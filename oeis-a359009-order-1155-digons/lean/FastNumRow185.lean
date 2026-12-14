import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow185
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof185 : fastRootRowOK 185 cuts185=true := by decide +kernel
theorem derivedNumericRowProof185 : rootRowOK 185 cuts185=true :=
  (fast_root_rows_eq 185 cuts185) ▸ fastNumericRowProof185
def fastNumericRow185 : CheckedRow := ⟨certified185,derivedNumericRowProof185⟩
end Recovery1155
