import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow257
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof257 : fastRootRowOK 257 cuts257=true := by decide +kernel
theorem derivedNumericRowProof257 : rootRowOK 257 cuts257=true :=
  (fast_root_rows_eq 257 cuts257) ▸ fastNumericRowProof257
def fastNumericRow257 : CheckedRow := ⟨certified257,derivedNumericRowProof257⟩
end Recovery1155
