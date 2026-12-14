import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow476
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof476 : fastRootRowOK 476 cuts476=true := by decide +kernel
theorem derivedNumericRowProof476 : rootRowOK 476 cuts476=true :=
  (fast_root_rows_eq 476 cuts476) ▸ fastNumericRowProof476
def fastNumericRow476 : CheckedRow := ⟨certified476,derivedNumericRowProof476⟩
end Recovery1155
