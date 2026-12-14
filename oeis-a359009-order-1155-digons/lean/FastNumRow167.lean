import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow167
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof167 : fastRootRowOK 167 cuts167=true := by decide +kernel
theorem derivedNumericRowProof167 : rootRowOK 167 cuts167=true :=
  (fast_root_rows_eq 167 cuts167) ▸ fastNumericRowProof167
def fastNumericRow167 : CheckedRow := ⟨certified167,derivedNumericRowProof167⟩
end Recovery1155
