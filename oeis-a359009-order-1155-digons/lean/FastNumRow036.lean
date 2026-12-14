import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow036
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof036 : fastRootRowOK 36 cuts036=true := by decide +kernel
theorem derivedNumericRowProof036 : rootRowOK 36 cuts036=true :=
  (fast_root_rows_eq 36 cuts036) ▸ fastNumericRowProof036
def fastNumericRow036 : CheckedRow := ⟨certified036,derivedNumericRowProof036⟩
end Recovery1155
