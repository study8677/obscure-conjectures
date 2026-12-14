import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow165
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof165 : fastRootRowOK 165 cuts165=true := by decide +kernel
theorem derivedNumericRowProof165 : rootRowOK 165 cuts165=true :=
  (fast_root_rows_eq 165 cuts165) ▸ fastNumericRowProof165
def fastNumericRow165 : CheckedRow := ⟨certified165,derivedNumericRowProof165⟩
end Recovery1155
