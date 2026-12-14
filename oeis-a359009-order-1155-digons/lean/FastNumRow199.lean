import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow199
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof199 : fastRootRowOK 199 cuts199=true := by decide +kernel
theorem derivedNumericRowProof199 : rootRowOK 199 cuts199=true :=
  (fast_root_rows_eq 199 cuts199) ▸ fastNumericRowProof199
def fastNumericRow199 : CheckedRow := ⟨certified199,derivedNumericRowProof199⟩
end Recovery1155
