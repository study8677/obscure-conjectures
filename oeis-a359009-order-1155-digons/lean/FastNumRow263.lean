import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow263
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof263 : fastRootRowOK 263 cuts263=true := by decide +kernel
theorem derivedNumericRowProof263 : rootRowOK 263 cuts263=true :=
  (fast_root_rows_eq 263 cuts263) ▸ fastNumericRowProof263
def fastNumericRow263 : CheckedRow := ⟨certified263,derivedNumericRowProof263⟩
end Recovery1155
