import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow437
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof437 : fastRootRowOK 437 cuts437=true := by decide +kernel
theorem derivedNumericRowProof437 : rootRowOK 437 cuts437=true :=
  (fast_root_rows_eq 437 cuts437) ▸ fastNumericRowProof437
def fastNumericRow437 : CheckedRow := ⟨certified437,derivedNumericRowProof437⟩
end Recovery1155
