import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow112
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof112 : fastRootRowOK 112 cuts112=true := by decide +kernel
theorem derivedNumericRowProof112 : rootRowOK 112 cuts112=true :=
  (fast_root_rows_eq 112 cuts112) ▸ fastNumericRowProof112
def fastNumericRow112 : CheckedRow := ⟨certified112,derivedNumericRowProof112⟩
end Recovery1155
