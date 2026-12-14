import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow304
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof304 : fastRootRowOK 304 cuts304=true := by decide +kernel
theorem derivedNumericRowProof304 : rootRowOK 304 cuts304=true :=
  (fast_root_rows_eq 304 cuts304) ▸ fastNumericRowProof304
def fastNumericRow304 : CheckedRow := ⟨certified304,derivedNumericRowProof304⟩
end Recovery1155
