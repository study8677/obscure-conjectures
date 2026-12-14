import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow387
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof387 : fastRootRowOK 387 cuts387=true := by decide +kernel
theorem derivedNumericRowProof387 : rootRowOK 387 cuts387=true :=
  (fast_root_rows_eq 387 cuts387) ▸ fastNumericRowProof387
def fastNumericRow387 : CheckedRow := ⟨certified387,derivedNumericRowProof387⟩
end Recovery1155
