import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow442
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof442 : fastRootRowOK 442 cuts442=true := by decide +kernel
theorem derivedNumericRowProof442 : rootRowOK 442 cuts442=true :=
  (fast_root_rows_eq 442 cuts442) ▸ fastNumericRowProof442
def fastNumericRow442 : CheckedRow := ⟨certified442,derivedNumericRowProof442⟩
end Recovery1155
