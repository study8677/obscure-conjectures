import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow468
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof468 : fastRootRowOK 468 cuts468=true := by decide +kernel
theorem derivedNumericRowProof468 : rootRowOK 468 cuts468=true :=
  (fast_root_rows_eq 468 cuts468) ▸ fastNumericRowProof468
def fastNumericRow468 : CheckedRow := ⟨certified468,derivedNumericRowProof468⟩
end Recovery1155
