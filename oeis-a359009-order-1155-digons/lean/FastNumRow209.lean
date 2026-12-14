import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow209
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof209 : fastRootRowOK 209 cuts209=true := by decide +kernel
theorem derivedNumericRowProof209 : rootRowOK 209 cuts209=true :=
  (fast_root_rows_eq 209 cuts209) ▸ fastNumericRowProof209
def fastNumericRow209 : CheckedRow := ⟨certified209,derivedNumericRowProof209⟩
end Recovery1155
