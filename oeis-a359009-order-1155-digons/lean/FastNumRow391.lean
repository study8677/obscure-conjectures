import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow391
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof391 : fastRootRowOK 391 cuts391=true := by decide +kernel
theorem derivedNumericRowProof391 : rootRowOK 391 cuts391=true :=
  (fast_root_rows_eq 391 cuts391) ▸ fastNumericRowProof391
def fastNumericRow391 : CheckedRow := ⟨certified391,derivedNumericRowProof391⟩
end Recovery1155
