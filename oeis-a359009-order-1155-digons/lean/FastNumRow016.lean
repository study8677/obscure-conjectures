import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow016
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof016 : fastRootRowOK 16 cuts016=true := by decide +kernel
theorem derivedNumericRowProof016 : rootRowOK 16 cuts016=true :=
  (fast_root_rows_eq 16 cuts016) ▸ fastNumericRowProof016
def fastNumericRow016 : CheckedRow := ⟨certified016,derivedNumericRowProof016⟩
end Recovery1155
