import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow548
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof548 : fastRootRowOK 548 cuts548=true := by decide +kernel
theorem derivedNumericRowProof548 : rootRowOK 548 cuts548=true :=
  (fast_root_rows_eq 548 cuts548) ▸ fastNumericRowProof548
def fastNumericRow548 : CheckedRow := ⟨certified548,derivedNumericRowProof548⟩
end Recovery1155
