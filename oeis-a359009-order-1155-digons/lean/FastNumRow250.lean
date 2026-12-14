import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow250
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof250 : fastRootRowOK 250 cuts250=true := by decide +kernel
theorem derivedNumericRowProof250 : rootRowOK 250 cuts250=true :=
  (fast_root_rows_eq 250 cuts250) ▸ fastNumericRowProof250
def fastNumericRow250 : CheckedRow := ⟨certified250,derivedNumericRowProof250⟩
end Recovery1155
