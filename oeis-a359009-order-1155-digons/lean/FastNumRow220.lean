import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow220
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof220 : fastRootRowOK 220 cuts220=true := by decide +kernel
theorem derivedNumericRowProof220 : rootRowOK 220 cuts220=true :=
  (fast_root_rows_eq 220 cuts220) ▸ fastNumericRowProof220
def fastNumericRow220 : CheckedRow := ⟨certified220,derivedNumericRowProof220⟩
end Recovery1155
