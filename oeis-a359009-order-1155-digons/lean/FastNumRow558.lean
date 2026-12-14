import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow558
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof558 : fastRootRowOK 558 cuts558=true := by decide +kernel
theorem derivedNumericRowProof558 : rootRowOK 558 cuts558=true :=
  (fast_root_rows_eq 558 cuts558) ▸ fastNumericRowProof558
def fastNumericRow558 : CheckedRow := ⟨certified558,derivedNumericRowProof558⟩
end Recovery1155
