import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow179
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof179 : fastRootRowOK 179 cuts179=true := by decide +kernel
theorem derivedNumericRowProof179 : rootRowOK 179 cuts179=true :=
  (fast_root_rows_eq 179 cuts179) ▸ fastNumericRowProof179
def fastNumericRow179 : CheckedRow := ⟨certified179,derivedNumericRowProof179⟩
end Recovery1155
