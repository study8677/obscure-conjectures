import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow271
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof271 : fastRootRowOK 271 cuts271=true := by decide +kernel
theorem derivedNumericRowProof271 : rootRowOK 271 cuts271=true :=
  (fast_root_rows_eq 271 cuts271) ▸ fastNumericRowProof271
def fastNumericRow271 : CheckedRow := ⟨certified271,derivedNumericRowProof271⟩
end Recovery1155
