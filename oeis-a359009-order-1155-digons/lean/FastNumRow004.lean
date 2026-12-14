import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow004
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof004 : fastRootRowOK 4 cuts004=true := by decide +kernel
theorem derivedNumericRowProof004 : rootRowOK 4 cuts004=true :=
  (fast_root_rows_eq 4 cuts004) ▸ fastNumericRowProof004
def fastNumericRow004 : CheckedRow := ⟨certified004,derivedNumericRowProof004⟩
end Recovery1155
