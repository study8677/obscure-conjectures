import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow574
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof574 : fastRootRowOK 574 cuts574=true := by decide +kernel
theorem derivedNumericRowProof574 : rootRowOK 574 cuts574=true :=
  (fast_root_rows_eq 574 cuts574) ▸ fastNumericRowProof574
def fastNumericRow574 : CheckedRow := ⟨certified574,derivedNumericRowProof574⟩
end Recovery1155
