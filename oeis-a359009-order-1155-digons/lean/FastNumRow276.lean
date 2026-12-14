import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow276
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof276 : fastRootRowOK 276 cuts276=true := by decide +kernel
theorem derivedNumericRowProof276 : rootRowOK 276 cuts276=true :=
  (fast_root_rows_eq 276 cuts276) ▸ fastNumericRowProof276
def fastNumericRow276 : CheckedRow := ⟨certified276,derivedNumericRowProof276⟩
end Recovery1155
