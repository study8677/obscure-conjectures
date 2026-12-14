import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow402
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof402 : fastRootRowOK 402 cuts402=true := by decide +kernel
theorem derivedNumericRowProof402 : rootRowOK 402 cuts402=true :=
  (fast_root_rows_eq 402 cuts402) ▸ fastNumericRowProof402
def fastNumericRow402 : CheckedRow := ⟨certified402,derivedNumericRowProof402⟩
end Recovery1155
