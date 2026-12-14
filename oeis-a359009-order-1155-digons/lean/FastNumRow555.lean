import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow555
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof555 : fastRootRowOK 555 cuts555=true := by decide +kernel
theorem derivedNumericRowProof555 : rootRowOK 555 cuts555=true :=
  (fast_root_rows_eq 555 cuts555) ▸ fastNumericRowProof555
def fastNumericRow555 : CheckedRow := ⟨certified555,derivedNumericRowProof555⟩
end Recovery1155
