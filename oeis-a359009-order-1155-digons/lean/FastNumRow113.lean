import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow113
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof113 : fastRootRowOK 113 cuts113=true := by decide +kernel
theorem derivedNumericRowProof113 : rootRowOK 113 cuts113=true :=
  (fast_root_rows_eq 113 cuts113) ▸ fastNumericRowProof113
def fastNumericRow113 : CheckedRow := ⟨certified113,derivedNumericRowProof113⟩
end Recovery1155
