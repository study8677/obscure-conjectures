import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow068
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof068 : fastRootRowOK 68 cuts068=true := by decide +kernel
theorem derivedNumericRowProof068 : rootRowOK 68 cuts068=true :=
  (fast_root_rows_eq 68 cuts068) ▸ fastNumericRowProof068
def fastNumericRow068 : CheckedRow := ⟨certified068,derivedNumericRowProof068⟩
end Recovery1155
