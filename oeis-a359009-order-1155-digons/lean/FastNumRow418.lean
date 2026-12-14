import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow418
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof418 : fastRootRowOK 418 cuts418=true := by decide +kernel
theorem derivedNumericRowProof418 : rootRowOK 418 cuts418=true :=
  (fast_root_rows_eq 418 cuts418) ▸ fastNumericRowProof418
def fastNumericRow418 : CheckedRow := ⟨certified418,derivedNumericRowProof418⟩
end Recovery1155
