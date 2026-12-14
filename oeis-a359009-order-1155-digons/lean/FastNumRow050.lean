import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow050
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof050 : fastRootRowOK 50 cuts050=true := by decide +kernel
theorem derivedNumericRowProof050 : rootRowOK 50 cuts050=true :=
  (fast_root_rows_eq 50 cuts050) ▸ fastNumericRowProof050
def fastNumericRow050 : CheckedRow := ⟨certified050,derivedNumericRowProof050⟩
end Recovery1155
