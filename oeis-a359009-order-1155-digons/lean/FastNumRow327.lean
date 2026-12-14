import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow327
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof327 : fastRootRowOK 327 cuts327=true := by decide +kernel
theorem derivedNumericRowProof327 : rootRowOK 327 cuts327=true :=
  (fast_root_rows_eq 327 cuts327) ▸ fastNumericRowProof327
def fastNumericRow327 : CheckedRow := ⟨certified327,derivedNumericRowProof327⟩
end Recovery1155
