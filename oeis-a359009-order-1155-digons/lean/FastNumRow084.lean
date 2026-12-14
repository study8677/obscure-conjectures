import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow084
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof084 : fastRootRowOK 84 cuts084=true := by decide +kernel
theorem derivedNumericRowProof084 : rootRowOK 84 cuts084=true :=
  (fast_root_rows_eq 84 cuts084) ▸ fastNumericRowProof084
def fastNumericRow084 : CheckedRow := ⟨certified084,derivedNumericRowProof084⟩
end Recovery1155
