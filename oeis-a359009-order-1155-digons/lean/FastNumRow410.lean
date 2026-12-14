import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow410
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof410 : fastRootRowOK 410 cuts410=true := by decide +kernel
theorem derivedNumericRowProof410 : rootRowOK 410 cuts410=true :=
  (fast_root_rows_eq 410 cuts410) ▸ fastNumericRowProof410
def fastNumericRow410 : CheckedRow := ⟨certified410,derivedNumericRowProof410⟩
end Recovery1155
