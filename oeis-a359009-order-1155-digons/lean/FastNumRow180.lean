import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow180
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof180 : fastRootRowOK 180 cuts180=true := by decide +kernel
theorem derivedNumericRowProof180 : rootRowOK 180 cuts180=true :=
  (fast_root_rows_eq 180 cuts180) ▸ fastNumericRowProof180
def fastNumericRow180 : CheckedRow := ⟨certified180,derivedNumericRowProof180⟩
end Recovery1155
