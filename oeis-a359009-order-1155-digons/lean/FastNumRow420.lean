import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow420
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof420 : fastRootRowOK 420 cuts420=true := by decide +kernel
theorem derivedNumericRowProof420 : rootRowOK 420 cuts420=true :=
  (fast_root_rows_eq 420 cuts420) ▸ fastNumericRowProof420
def fastNumericRow420 : CheckedRow := ⟨certified420,derivedNumericRowProof420⟩
end Recovery1155
