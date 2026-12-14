import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow253
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof253 : fastRootRowOK 253 cuts253=true := by decide +kernel
theorem derivedNumericRowProof253 : rootRowOK 253 cuts253=true :=
  (fast_root_rows_eq 253 cuts253) ▸ fastNumericRowProof253
def fastNumericRow253 : CheckedRow := ⟨certified253,derivedNumericRowProof253⟩
end Recovery1155
