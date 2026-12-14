import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow319
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof319 : fastRootRowOK 319 cuts319=true := by decide +kernel
theorem derivedNumericRowProof319 : rootRowOK 319 cuts319=true :=
  (fast_root_rows_eq 319 cuts319) ▸ fastNumericRowProof319
def fastNumericRow319 : CheckedRow := ⟨certified319,derivedNumericRowProof319⟩
end Recovery1155
