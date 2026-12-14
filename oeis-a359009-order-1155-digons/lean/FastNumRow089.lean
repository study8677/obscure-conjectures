import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow089
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof089 : fastRootRowOK 89 cuts089=true := by decide +kernel
theorem derivedNumericRowProof089 : rootRowOK 89 cuts089=true :=
  (fast_root_rows_eq 89 cuts089) ▸ fastNumericRowProof089
def fastNumericRow089 : CheckedRow := ⟨certified089,derivedNumericRowProof089⟩
end Recovery1155
