import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow564
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof564 : fastRootRowOK 564 cuts564=true := by decide +kernel
theorem derivedNumericRowProof564 : rootRowOK 564 cuts564=true :=
  (fast_root_rows_eq 564 cuts564) ▸ fastNumericRowProof564
def fastNumericRow564 : CheckedRow := ⟨certified564,derivedNumericRowProof564⟩
end Recovery1155
