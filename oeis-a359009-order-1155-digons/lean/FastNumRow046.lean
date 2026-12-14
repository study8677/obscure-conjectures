import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow046
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof046 : fastRootRowOK 46 cuts046=true := by decide +kernel
theorem derivedNumericRowProof046 : rootRowOK 46 cuts046=true :=
  (fast_root_rows_eq 46 cuts046) ▸ fastNumericRowProof046
def fastNumericRow046 : CheckedRow := ⟨certified046,derivedNumericRowProof046⟩
end Recovery1155
