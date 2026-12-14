import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow077
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof077 : fastRootRowOK 77 cuts077=true := by decide +kernel
theorem derivedNumericRowProof077 : rootRowOK 77 cuts077=true :=
  (fast_root_rows_eq 77 cuts077) ▸ fastNumericRowProof077
def fastNumericRow077 : CheckedRow := ⟨certified077,derivedNumericRowProof077⟩
end Recovery1155
