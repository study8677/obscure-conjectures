import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow349
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof349 : fastRootRowOK 349 cuts349=true := by decide +kernel
theorem derivedNumericRowProof349 : rootRowOK 349 cuts349=true :=
  (fast_root_rows_eq 349 cuts349) ▸ fastNumericRowProof349
def fastNumericRow349 : CheckedRow := ⟨certified349,derivedNumericRowProof349⟩
end Recovery1155
