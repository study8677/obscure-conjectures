import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow275
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof275 : fastRootRowOK 275 cuts275=true := by decide +kernel
theorem derivedNumericRowProof275 : rootRowOK 275 cuts275=true :=
  (fast_root_rows_eq 275 cuts275) ▸ fastNumericRowProof275
def fastNumericRow275 : CheckedRow := ⟨certified275,derivedNumericRowProof275⟩
end Recovery1155
