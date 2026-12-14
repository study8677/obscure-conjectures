import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow353
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof353 : fastRootRowOK 353 cuts353=true := by decide +kernel
theorem derivedNumericRowProof353 : rootRowOK 353 cuts353=true :=
  (fast_root_rows_eq 353 cuts353) ▸ fastNumericRowProof353
def fastNumericRow353 : CheckedRow := ⟨certified353,derivedNumericRowProof353⟩
end Recovery1155
