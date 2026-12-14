import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow436
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof436 : fastRootRowOK 436 cuts436=true := by decide +kernel
theorem derivedNumericRowProof436 : rootRowOK 436 cuts436=true :=
  (fast_root_rows_eq 436 cuts436) ▸ fastNumericRowProof436
def fastNumericRow436 : CheckedRow := ⟨certified436,derivedNumericRowProof436⟩
end Recovery1155
