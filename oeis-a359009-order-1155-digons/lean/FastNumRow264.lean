import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow264
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof264 : fastRootRowOK 264 cuts264=true := by decide +kernel
theorem derivedNumericRowProof264 : rootRowOK 264 cuts264=true :=
  (fast_root_rows_eq 264 cuts264) ▸ fastNumericRowProof264
def fastNumericRow264 : CheckedRow := ⟨certified264,derivedNumericRowProof264⟩
end Recovery1155
