import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow417
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof417 : fastRootRowOK 417 cuts417=true := by decide +kernel
theorem derivedNumericRowProof417 : rootRowOK 417 cuts417=true :=
  (fast_root_rows_eq 417 cuts417) ▸ fastNumericRowProof417
def fastNumericRow417 : CheckedRow := ⟨certified417,derivedNumericRowProof417⟩
end Recovery1155
