import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow456
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof456 : fastRootRowOK 456 cuts456=true := by decide +kernel
theorem derivedNumericRowProof456 : rootRowOK 456 cuts456=true :=
  (fast_root_rows_eq 456 cuts456) ▸ fastNumericRowProof456
def fastNumericRow456 : CheckedRow := ⟨certified456,derivedNumericRowProof456⟩
end Recovery1155
