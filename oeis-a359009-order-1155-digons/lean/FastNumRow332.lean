import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow332
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof332 : fastRootRowOK 332 cuts332=true := by decide +kernel
theorem derivedNumericRowProof332 : rootRowOK 332 cuts332=true :=
  (fast_root_rows_eq 332 cuts332) ▸ fastNumericRowProof332
def fastNumericRow332 : CheckedRow := ⟨certified332,derivedNumericRowProof332⟩
end Recovery1155
