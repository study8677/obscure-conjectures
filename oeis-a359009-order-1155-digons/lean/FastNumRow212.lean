import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow212
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof212 : fastRootRowOK 212 cuts212=true := by decide +kernel
theorem derivedNumericRowProof212 : rootRowOK 212 cuts212=true :=
  (fast_root_rows_eq 212 cuts212) ▸ fastNumericRowProof212
def fastNumericRow212 : CheckedRow := ⟨certified212,derivedNumericRowProof212⟩
end Recovery1155
