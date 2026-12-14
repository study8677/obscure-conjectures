import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow518
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof518 : fastRootRowOK 518 cuts518=true := by decide +kernel
theorem derivedNumericRowProof518 : rootRowOK 518 cuts518=true :=
  (fast_root_rows_eq 518 cuts518) ▸ fastNumericRowProof518
def fastNumericRow518 : CheckedRow := ⟨certified518,derivedNumericRowProof518⟩
end Recovery1155
