import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow528
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof528 : fastRootRowOK 528 cuts528=true := by decide +kernel
theorem derivedNumericRowProof528 : rootRowOK 528 cuts528=true :=
  (fast_root_rows_eq 528 cuts528) ▸ fastNumericRowProof528
def fastNumericRow528 : CheckedRow := ⟨certified528,derivedNumericRowProof528⟩
end Recovery1155
