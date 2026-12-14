import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow310
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof310 : fastRootRowOK 310 cuts310=true := by decide +kernel
theorem derivedNumericRowProof310 : rootRowOK 310 cuts310=true :=
  (fast_root_rows_eq 310 cuts310) ▸ fastNumericRowProof310
def fastNumericRow310 : CheckedRow := ⟨certified310,derivedNumericRowProof310⟩
end Recovery1155
