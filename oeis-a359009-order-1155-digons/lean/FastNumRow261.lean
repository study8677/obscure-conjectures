import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow261
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof261 : fastRootRowOK 261 cuts261=true := by decide +kernel
theorem derivedNumericRowProof261 : rootRowOK 261 cuts261=true :=
  (fast_root_rows_eq 261 cuts261) ▸ fastNumericRowProof261
def fastNumericRow261 : CheckedRow := ⟨certified261,derivedNumericRowProof261⟩
end Recovery1155
