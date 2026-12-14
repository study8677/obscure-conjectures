import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow301
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof301 : fastRootRowOK 301 cuts301=true := by decide +kernel
theorem derivedNumericRowProof301 : rootRowOK 301 cuts301=true :=
  (fast_root_rows_eq 301 cuts301) ▸ fastNumericRowProof301
def fastNumericRow301 : CheckedRow := ⟨certified301,derivedNumericRowProof301⟩
end Recovery1155
