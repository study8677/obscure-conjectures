import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow248
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof248 : fastRootRowOK 248 cuts248=true := by decide +kernel
theorem derivedNumericRowProof248 : rootRowOK 248 cuts248=true :=
  (fast_root_rows_eq 248 cuts248) ▸ fastNumericRowProof248
def fastNumericRow248 : CheckedRow := ⟨certified248,derivedNumericRowProof248⟩
end Recovery1155
