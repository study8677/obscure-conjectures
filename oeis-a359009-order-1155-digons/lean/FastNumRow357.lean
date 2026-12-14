import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow357
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof357 : fastRootRowOK 357 cuts357=true := by decide +kernel
theorem derivedNumericRowProof357 : rootRowOK 357 cuts357=true :=
  (fast_root_rows_eq 357 cuts357) ▸ fastNumericRowProof357
def fastNumericRow357 : CheckedRow := ⟨certified357,derivedNumericRowProof357⟩
end Recovery1155
