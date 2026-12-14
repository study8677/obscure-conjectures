import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow118
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof118 : fastRootRowOK 118 cuts118=true := by decide +kernel
theorem derivedNumericRowProof118 : rootRowOK 118 cuts118=true :=
  (fast_root_rows_eq 118 cuts118) ▸ fastNumericRowProof118
def fastNumericRow118 : CheckedRow := ⟨certified118,derivedNumericRowProof118⟩
end Recovery1155
