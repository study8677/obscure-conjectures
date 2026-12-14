import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow475
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof475 : fastRootRowOK 475 cuts475=true := by decide +kernel
theorem derivedNumericRowProof475 : rootRowOK 475 cuts475=true :=
  (fast_root_rows_eq 475 cuts475) ▸ fastNumericRowProof475
def fastNumericRow475 : CheckedRow := ⟨certified475,derivedNumericRowProof475⟩
end Recovery1155
