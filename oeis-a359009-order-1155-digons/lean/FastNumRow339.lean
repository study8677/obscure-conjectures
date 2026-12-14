import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow339
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof339 : fastRootRowOK 339 cuts339=true := by decide +kernel
theorem derivedNumericRowProof339 : rootRowOK 339 cuts339=true :=
  (fast_root_rows_eq 339 cuts339) ▸ fastNumericRowProof339
def fastNumericRow339 : CheckedRow := ⟨certified339,derivedNumericRowProof339⟩
end Recovery1155
