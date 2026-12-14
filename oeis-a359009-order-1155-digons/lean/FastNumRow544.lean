import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow544
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof544 : fastRootRowOK 544 cuts544=true := by decide +kernel
theorem derivedNumericRowProof544 : rootRowOK 544 cuts544=true :=
  (fast_root_rows_eq 544 cuts544) ▸ fastNumericRowProof544
def fastNumericRow544 : CheckedRow := ⟨certified544,derivedNumericRowProof544⟩
end Recovery1155
