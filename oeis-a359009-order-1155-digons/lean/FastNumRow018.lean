import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow018
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof018 : fastRootRowOK 18 cuts018=true := by decide +kernel
theorem derivedNumericRowProof018 : rootRowOK 18 cuts018=true :=
  (fast_root_rows_eq 18 cuts018) ▸ fastNumericRowProof018
def fastNumericRow018 : CheckedRow := ⟨certified018,derivedNumericRowProof018⟩
end Recovery1155
