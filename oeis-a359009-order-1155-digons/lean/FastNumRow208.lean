import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow208
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof208 : fastRootRowOK 208 cuts208=true := by decide +kernel
theorem derivedNumericRowProof208 : rootRowOK 208 cuts208=true :=
  (fast_root_rows_eq 208 cuts208) ▸ fastNumericRowProof208
def fastNumericRow208 : CheckedRow := ⟨certified208,derivedNumericRowProof208⟩
end Recovery1155
