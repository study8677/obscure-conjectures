import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow252
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof252 : fastRootRowOK 252 cuts252=true := by decide +kernel
theorem derivedNumericRowProof252 : rootRowOK 252 cuts252=true :=
  (fast_root_rows_eq 252 cuts252) ▸ fastNumericRowProof252
def fastNumericRow252 : CheckedRow := ⟨certified252,derivedNumericRowProof252⟩
end Recovery1155
