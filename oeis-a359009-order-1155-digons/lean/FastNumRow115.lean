import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow115
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof115 : fastRootRowOK 115 cuts115=true := by decide +kernel
theorem derivedNumericRowProof115 : rootRowOK 115 cuts115=true :=
  (fast_root_rows_eq 115 cuts115) ▸ fastNumericRowProof115
def fastNumericRow115 : CheckedRow := ⟨certified115,derivedNumericRowProof115⟩
end Recovery1155
