import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow066
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof066 : fastRootRowOK 66 cuts066=true := by decide +kernel
theorem derivedNumericRowProof066 : rootRowOK 66 cuts066=true :=
  (fast_root_rows_eq 66 cuts066) ▸ fastNumericRowProof066
def fastNumericRow066 : CheckedRow := ⟨certified066,derivedNumericRowProof066⟩
end Recovery1155
