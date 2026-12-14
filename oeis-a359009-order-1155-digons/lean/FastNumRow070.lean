import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow070
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof070 : fastRootRowOK 70 cuts070=true := by decide +kernel
theorem derivedNumericRowProof070 : rootRowOK 70 cuts070=true :=
  (fast_root_rows_eq 70 cuts070) ▸ fastNumericRowProof070
def fastNumericRow070 : CheckedRow := ⟨certified070,derivedNumericRowProof070⟩
end Recovery1155
