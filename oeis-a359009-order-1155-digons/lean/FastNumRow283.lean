import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow283
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof283 : fastRootRowOK 283 cuts283=true := by decide +kernel
theorem derivedNumericRowProof283 : rootRowOK 283 cuts283=true :=
  (fast_root_rows_eq 283 cuts283) ▸ fastNumericRowProof283
def fastNumericRow283 : CheckedRow := ⟨certified283,derivedNumericRowProof283⟩
end Recovery1155
