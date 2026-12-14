import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow079
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof079 : fastRootRowOK 79 cuts079=true := by decide +kernel
theorem derivedNumericRowProof079 : rootRowOK 79 cuts079=true :=
  (fast_root_rows_eq 79 cuts079) ▸ fastNumericRowProof079
def fastNumericRow079 : CheckedRow := ⟨certified079,derivedNumericRowProof079⟩
end Recovery1155
