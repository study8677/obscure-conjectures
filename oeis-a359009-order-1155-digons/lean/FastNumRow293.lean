import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow293
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof293 : fastRootRowOK 293 cuts293=true := by decide +kernel
theorem derivedNumericRowProof293 : rootRowOK 293 cuts293=true :=
  (fast_root_rows_eq 293 cuts293) ▸ fastNumericRowProof293
def fastNumericRow293 : CheckedRow := ⟨certified293,derivedNumericRowProof293⟩
end Recovery1155
