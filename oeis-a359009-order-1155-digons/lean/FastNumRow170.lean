import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow170
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof170 : fastRootRowOK 170 cuts170=true := by decide +kernel
theorem derivedNumericRowProof170 : rootRowOK 170 cuts170=true :=
  (fast_root_rows_eq 170 cuts170) ▸ fastNumericRowProof170
def fastNumericRow170 : CheckedRow := ⟨certified170,derivedNumericRowProof170⟩
end Recovery1155
