import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow298
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof298 : fastRootRowOK 298 cuts298=true := by decide +kernel
theorem derivedNumericRowProof298 : rootRowOK 298 cuts298=true :=
  (fast_root_rows_eq 298 cuts298) ▸ fastNumericRowProof298
def fastNumericRow298 : CheckedRow := ⟨certified298,derivedNumericRowProof298⟩
end Recovery1155
