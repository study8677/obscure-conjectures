import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow291
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof291 : fastRootRowOK 291 cuts291=true := by decide +kernel
theorem derivedNumericRowProof291 : rootRowOK 291 cuts291=true :=
  (fast_root_rows_eq 291 cuts291) ▸ fastNumericRowProof291
def fastNumericRow291 : CheckedRow := ⟨certified291,derivedNumericRowProof291⟩
end Recovery1155
