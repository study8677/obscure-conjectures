import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow071
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof071 : fastRootRowOK 71 cuts071=true := by decide +kernel
theorem derivedNumericRowProof071 : rootRowOK 71 cuts071=true :=
  (fast_root_rows_eq 71 cuts071) ▸ fastNumericRowProof071
def fastNumericRow071 : CheckedRow := ⟨certified071,derivedNumericRowProof071⟩
end Recovery1155
