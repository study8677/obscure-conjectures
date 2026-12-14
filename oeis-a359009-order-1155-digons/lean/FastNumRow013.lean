import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow013
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof013 : fastRootRowOK 13 cuts013=true := by decide +kernel
theorem derivedNumericRowProof013 : rootRowOK 13 cuts013=true :=
  (fast_root_rows_eq 13 cuts013) ▸ fastNumericRowProof013
def fastNumericRow013 : CheckedRow := ⟨certified013,derivedNumericRowProof013⟩
end Recovery1155
