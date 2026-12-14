import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow348
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof348 : fastRootRowOK 348 cuts348=true := by decide +kernel
theorem derivedNumericRowProof348 : rootRowOK 348 cuts348=true :=
  (fast_root_rows_eq 348 cuts348) ▸ fastNumericRowProof348
def fastNumericRow348 : CheckedRow := ⟨certified348,derivedNumericRowProof348⟩
end Recovery1155
