import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow134
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof134 : fastRootRowOK 134 cuts134=true := by decide +kernel
theorem derivedNumericRowProof134 : rootRowOK 134 cuts134=true :=
  (fast_root_rows_eq 134 cuts134) ▸ fastNumericRowProof134
def fastNumericRow134 : CheckedRow := ⟨certified134,derivedNumericRowProof134⟩
end Recovery1155
