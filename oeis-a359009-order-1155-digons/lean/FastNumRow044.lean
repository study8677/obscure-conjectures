import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow044
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof044 : fastRootRowOK 44 cuts044=true := by decide +kernel
theorem derivedNumericRowProof044 : rootRowOK 44 cuts044=true :=
  (fast_root_rows_eq 44 cuts044) ▸ fastNumericRowProof044
def fastNumericRow044 : CheckedRow := ⟨certified044,derivedNumericRowProof044⟩
end Recovery1155
