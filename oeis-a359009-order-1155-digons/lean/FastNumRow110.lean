import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow110
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof110 : fastRootRowOK 110 cuts110=true := by decide +kernel
theorem derivedNumericRowProof110 : rootRowOK 110 cuts110=true :=
  (fast_root_rows_eq 110 cuts110) ▸ fastNumericRowProof110
def fastNumericRow110 : CheckedRow := ⟨certified110,derivedNumericRowProof110⟩
end Recovery1155
