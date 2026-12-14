import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow467
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof467 : fastRootRowOK 467 cuts467=true := by decide +kernel
theorem derivedNumericRowProof467 : rootRowOK 467 cuts467=true :=
  (fast_root_rows_eq 467 cuts467) ▸ fastNumericRowProof467
def fastNumericRow467 : CheckedRow := ⟨certified467,derivedNumericRowProof467⟩
end Recovery1155
