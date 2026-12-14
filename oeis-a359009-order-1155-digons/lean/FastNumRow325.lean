import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow325
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof325 : fastRootRowOK 325 cuts325=true := by decide +kernel
theorem derivedNumericRowProof325 : rootRowOK 325 cuts325=true :=
  (fast_root_rows_eq 325 cuts325) ▸ fastNumericRowProof325
def fastNumericRow325 : CheckedRow := ⟨certified325,derivedNumericRowProof325⟩
end Recovery1155
