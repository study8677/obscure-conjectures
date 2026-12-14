import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow006
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof006 : fastRootRowOK 6 cuts006=true := by decide +kernel
theorem derivedNumericRowProof006 : rootRowOK 6 cuts006=true :=
  (fast_root_rows_eq 6 cuts006) ▸ fastNumericRowProof006
def fastNumericRow006 : CheckedRow := ⟨certified006,derivedNumericRowProof006⟩
end Recovery1155
