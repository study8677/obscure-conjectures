import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow566
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof566 : fastRootRowOK 566 cuts566=true := by decide +kernel
theorem derivedNumericRowProof566 : rootRowOK 566 cuts566=true :=
  (fast_root_rows_eq 566 cuts566) ▸ fastNumericRowProof566
def fastNumericRow566 : CheckedRow := ⟨certified566,derivedNumericRowProof566⟩
end Recovery1155
