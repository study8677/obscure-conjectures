import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow378
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof378 : fastRootRowOK 378 cuts378=true := by decide +kernel
theorem derivedNumericRowProof378 : rootRowOK 378 cuts378=true :=
  (fast_root_rows_eq 378 cuts378) ▸ fastNumericRowProof378
def fastNumericRow378 : CheckedRow := ⟨certified378,derivedNumericRowProof378⟩
end Recovery1155
