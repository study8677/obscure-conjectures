import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow215
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof215 : fastRootRowOK 215 cuts215=true := by decide +kernel
theorem derivedNumericRowProof215 : rootRowOK 215 cuts215=true :=
  (fast_root_rows_eq 215 cuts215) ▸ fastNumericRowProof215
def fastNumericRow215 : CheckedRow := ⟨certified215,derivedNumericRowProof215⟩
end Recovery1155
