import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow040
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof040 : fastRootRowOK 40 cuts040=true := by decide +kernel
theorem derivedNumericRowProof040 : rootRowOK 40 cuts040=true :=
  (fast_root_rows_eq 40 cuts040) ▸ fastNumericRowProof040
def fastNumericRow040 : CheckedRow := ⟨certified040,derivedNumericRowProof040⟩
end Recovery1155
