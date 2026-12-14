import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow132
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof132 : fastRootRowOK 132 cuts132=true := by decide +kernel
theorem derivedNumericRowProof132 : rootRowOK 132 cuts132=true :=
  (fast_root_rows_eq 132 cuts132) ▸ fastNumericRowProof132
def fastNumericRow132 : CheckedRow := ⟨certified132,derivedNumericRowProof132⟩
end Recovery1155
