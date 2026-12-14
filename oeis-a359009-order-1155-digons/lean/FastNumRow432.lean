import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow432
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof432 : fastRootRowOK 432 cuts432=true := by decide +kernel
theorem derivedNumericRowProof432 : rootRowOK 432 cuts432=true :=
  (fast_root_rows_eq 432 cuts432) ▸ fastNumericRowProof432
def fastNumericRow432 : CheckedRow := ⟨certified432,derivedNumericRowProof432⟩
end Recovery1155
