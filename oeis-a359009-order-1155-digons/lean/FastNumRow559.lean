import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow559
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof559 : fastRootRowOK 559 cuts559=true := by decide +kernel
theorem derivedNumericRowProof559 : rootRowOK 559 cuts559=true :=
  (fast_root_rows_eq 559 cuts559) ▸ fastNumericRowProof559
def fastNumericRow559 : CheckedRow := ⟨certified559,derivedNumericRowProof559⟩
end Recovery1155
