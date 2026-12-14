import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow096
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof096 : fastRootRowOK 96 cuts096=true := by decide +kernel
theorem derivedNumericRowProof096 : rootRowOK 96 cuts096=true :=
  (fast_root_rows_eq 96 cuts096) ▸ fastNumericRowProof096
def fastNumericRow096 : CheckedRow := ⟨certified096,derivedNumericRowProof096⟩
end Recovery1155
