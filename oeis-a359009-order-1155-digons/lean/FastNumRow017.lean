import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow017
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof017 : fastRootRowOK 17 cuts017=true := by decide +kernel
theorem derivedNumericRowProof017 : rootRowOK 17 cuts017=true :=
  (fast_root_rows_eq 17 cuts017) ▸ fastNumericRowProof017
def fastNumericRow017 : CheckedRow := ⟨certified017,derivedNumericRowProof017⟩
end Recovery1155
