import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow154
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof154 : fastRootRowOK 154 cuts154=true := by decide +kernel
theorem derivedNumericRowProof154 : rootRowOK 154 cuts154=true :=
  (fast_root_rows_eq 154 cuts154) ▸ fastNumericRowProof154
def fastNumericRow154 : CheckedRow := ⟨certified154,derivedNumericRowProof154⟩
end Recovery1155
