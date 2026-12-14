import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow423
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof423 : fastRootRowOK 423 cuts423=true := by decide +kernel
theorem derivedNumericRowProof423 : rootRowOK 423 cuts423=true :=
  (fast_root_rows_eq 423 cuts423) ▸ fastNumericRowProof423
def fastNumericRow423 : CheckedRow := ⟨certified423,derivedNumericRowProof423⟩
end Recovery1155
