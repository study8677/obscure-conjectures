import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow352
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof352 : fastRootRowOK 352 cuts352=true := by decide +kernel
theorem derivedNumericRowProof352 : rootRowOK 352 cuts352=true :=
  (fast_root_rows_eq 352 cuts352) ▸ fastNumericRowProof352
def fastNumericRow352 : CheckedRow := ⟨certified352,derivedNumericRowProof352⟩
end Recovery1155
