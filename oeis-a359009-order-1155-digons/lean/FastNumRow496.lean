import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow496
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof496 : fastRootRowOK 496 cuts496=true := by decide +kernel
theorem derivedNumericRowProof496 : rootRowOK 496 cuts496=true :=
  (fast_root_rows_eq 496 cuts496) ▸ fastNumericRowProof496
def fastNumericRow496 : CheckedRow := ⟨certified496,derivedNumericRowProof496⟩
end Recovery1155
