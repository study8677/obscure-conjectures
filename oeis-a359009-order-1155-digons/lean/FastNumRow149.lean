import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow149
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof149 : fastRootRowOK 149 cuts149=true := by decide +kernel
theorem derivedNumericRowProof149 : rootRowOK 149 cuts149=true :=
  (fast_root_rows_eq 149 cuts149) ▸ fastNumericRowProof149
def fastNumericRow149 : CheckedRow := ⟨certified149,derivedNumericRowProof149⟩
end Recovery1155
