import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow280
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof280 : fastRootRowOK 280 cuts280=true := by decide +kernel
theorem derivedNumericRowProof280 : rootRowOK 280 cuts280=true :=
  (fast_root_rows_eq 280 cuts280) ▸ fastNumericRowProof280
def fastNumericRow280 : CheckedRow := ⟨certified280,derivedNumericRowProof280⟩
end Recovery1155
