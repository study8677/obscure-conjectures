import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow482
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof482 : fastRootRowOK 482 cuts482=true := by decide +kernel
theorem derivedNumericRowProof482 : rootRowOK 482 cuts482=true :=
  (fast_root_rows_eq 482 cuts482) ▸ fastNumericRowProof482
def fastNumericRow482 : CheckedRow := ⟨certified482,derivedNumericRowProof482⟩
end Recovery1155
