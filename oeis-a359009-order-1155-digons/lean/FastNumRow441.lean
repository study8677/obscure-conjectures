import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow441
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof441 : fastRootRowOK 441 cuts441=true := by decide +kernel
theorem derivedNumericRowProof441 : rootRowOK 441 cuts441=true :=
  (fast_root_rows_eq 441 cuts441) ▸ fastNumericRowProof441
def fastNumericRow441 : CheckedRow := ⟨certified441,derivedNumericRowProof441⟩
end Recovery1155
