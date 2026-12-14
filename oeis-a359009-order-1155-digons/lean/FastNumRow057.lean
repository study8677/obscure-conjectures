import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow057
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof057 : fastRootRowOK 57 cuts057=true := by decide +kernel
theorem derivedNumericRowProof057 : rootRowOK 57 cuts057=true :=
  (fast_root_rows_eq 57 cuts057) ▸ fastNumericRowProof057
def fastNumericRow057 : CheckedRow := ⟨certified057,derivedNumericRowProof057⟩
end Recovery1155
