import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow556
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof556 : fastRootRowOK 556 cuts556=true := by decide +kernel
theorem derivedNumericRowProof556 : rootRowOK 556 cuts556=true :=
  (fast_root_rows_eq 556 cuts556) ▸ fastNumericRowProof556
def fastNumericRow556 : CheckedRow := ⟨certified556,derivedNumericRowProof556⟩
end Recovery1155
