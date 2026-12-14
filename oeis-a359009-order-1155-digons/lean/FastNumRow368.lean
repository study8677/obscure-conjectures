import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow368
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof368 : fastRootRowOK 368 cuts368=true := by decide +kernel
theorem derivedNumericRowProof368 : rootRowOK 368 cuts368=true :=
  (fast_root_rows_eq 368 cuts368) ▸ fastNumericRowProof368
def fastNumericRow368 : CheckedRow := ⟨certified368,derivedNumericRowProof368⟩
end Recovery1155
