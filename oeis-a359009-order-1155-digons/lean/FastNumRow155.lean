import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow155
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof155 : fastRootRowOK 155 cuts155=true := by decide +kernel
theorem derivedNumericRowProof155 : rootRowOK 155 cuts155=true :=
  (fast_root_rows_eq 155 cuts155) ▸ fastNumericRowProof155
def fastNumericRow155 : CheckedRow := ⟨certified155,derivedNumericRowProof155⟩
end Recovery1155
