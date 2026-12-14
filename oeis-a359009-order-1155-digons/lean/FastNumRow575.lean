import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow575
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof575 : fastRootRowOK 575 cuts575=true := by decide +kernel
theorem derivedNumericRowProof575 : rootRowOK 575 cuts575=true :=
  (fast_root_rows_eq 575 cuts575) ▸ fastNumericRowProof575
def fastNumericRow575 : CheckedRow := ⟨certified575,derivedNumericRowProof575⟩
end Recovery1155
