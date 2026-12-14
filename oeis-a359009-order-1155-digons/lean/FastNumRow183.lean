import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow183
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof183 : fastRootRowOK 183 cuts183=true := by decide +kernel
theorem derivedNumericRowProof183 : rootRowOK 183 cuts183=true :=
  (fast_root_rows_eq 183 cuts183) ▸ fastNumericRowProof183
def fastNumericRow183 : CheckedRow := ⟨certified183,derivedNumericRowProof183⟩
end Recovery1155
