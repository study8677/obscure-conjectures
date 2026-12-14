import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow452
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof452 : fastRootRowOK 452 cuts452=true := by decide +kernel
theorem derivedNumericRowProof452 : rootRowOK 452 cuts452=true :=
  (fast_root_rows_eq 452 cuts452) ▸ fastNumericRowProof452
def fastNumericRow452 : CheckedRow := ⟨certified452,derivedNumericRowProof452⟩
end Recovery1155
