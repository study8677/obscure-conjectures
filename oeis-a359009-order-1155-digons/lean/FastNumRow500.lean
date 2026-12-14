import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow500
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof500 : fastRootRowOK 500 cuts500=true := by decide +kernel
theorem derivedNumericRowProof500 : rootRowOK 500 cuts500=true :=
  (fast_root_rows_eq 500 cuts500) ▸ fastNumericRowProof500
def fastNumericRow500 : CheckedRow := ⟨certified500,derivedNumericRowProof500⟩
end Recovery1155
