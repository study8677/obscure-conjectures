import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow573
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof573 : fastRootRowOK 573 cuts573=true := by decide +kernel
theorem derivedNumericRowProof573 : rootRowOK 573 cuts573=true :=
  (fast_root_rows_eq 573 cuts573) ▸ fastNumericRowProof573
def fastNumericRow573 : CheckedRow := ⟨certified573,derivedNumericRowProof573⟩
end Recovery1155
