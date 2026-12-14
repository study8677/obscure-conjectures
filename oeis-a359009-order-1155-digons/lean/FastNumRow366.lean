import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow366
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof366 : fastRootRowOK 366 cuts366=true := by decide +kernel
theorem derivedNumericRowProof366 : rootRowOK 366 cuts366=true :=
  (fast_root_rows_eq 366 cuts366) ▸ fastNumericRowProof366
def fastNumericRow366 : CheckedRow := ⟨certified366,derivedNumericRowProof366⟩
end Recovery1155
