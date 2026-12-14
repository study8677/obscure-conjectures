import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow473
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof473 : fastRootRowOK 473 cuts473=true := by decide +kernel
theorem derivedNumericRowProof473 : rootRowOK 473 cuts473=true :=
  (fast_root_rows_eq 473 cuts473) ▸ fastNumericRowProof473
def fastNumericRow473 : CheckedRow := ⟨certified473,derivedNumericRowProof473⟩
end Recovery1155
