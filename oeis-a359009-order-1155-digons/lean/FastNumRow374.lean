import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow374
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof374 : fastRootRowOK 374 cuts374=true := by decide +kernel
theorem derivedNumericRowProof374 : rootRowOK 374 cuts374=true :=
  (fast_root_rows_eq 374 cuts374) ▸ fastNumericRowProof374
def fastNumericRow374 : CheckedRow := ⟨certified374,derivedNumericRowProof374⟩
end Recovery1155
