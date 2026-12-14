import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow197
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof197 : fastRootRowOK 197 cuts197=true := by decide +kernel
theorem derivedNumericRowProof197 : rootRowOK 197 cuts197=true :=
  (fast_root_rows_eq 197 cuts197) ▸ fastNumericRowProof197
def fastNumericRow197 : CheckedRow := ⟨certified197,derivedNumericRowProof197⟩
end Recovery1155
