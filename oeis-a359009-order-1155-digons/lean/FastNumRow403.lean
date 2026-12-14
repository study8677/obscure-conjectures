import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow403
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof403 : fastRootRowOK 403 cuts403=true := by decide +kernel
theorem derivedNumericRowProof403 : rootRowOK 403 cuts403=true :=
  (fast_root_rows_eq 403 cuts403) ▸ fastNumericRowProof403
def fastNumericRow403 : CheckedRow := ⟨certified403,derivedNumericRowProof403⟩
end Recovery1155
