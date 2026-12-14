import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow270
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof270 : fastRootRowOK 270 cuts270=true := by decide +kernel
theorem derivedNumericRowProof270 : rootRowOK 270 cuts270=true :=
  (fast_root_rows_eq 270 cuts270) ▸ fastNumericRowProof270
def fastNumericRow270 : CheckedRow := ⟨certified270,derivedNumericRowProof270⟩
end Recovery1155
