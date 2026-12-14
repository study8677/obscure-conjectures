import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow407
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof407 : fastRootRowOK 407 cuts407=true := by decide +kernel
theorem derivedNumericRowProof407 : rootRowOK 407 cuts407=true :=
  (fast_root_rows_eq 407 cuts407) ▸ fastNumericRowProof407
def fastNumericRow407 : CheckedRow := ⟨certified407,derivedNumericRowProof407⟩
end Recovery1155
