import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow067
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof067 : fastRootRowOK 67 cuts067=true := by decide +kernel
theorem derivedNumericRowProof067 : rootRowOK 67 cuts067=true :=
  (fast_root_rows_eq 67 cuts067) ▸ fastNumericRowProof067
def fastNumericRow067 : CheckedRow := ⟨certified067,derivedNumericRowProof067⟩
end Recovery1155
