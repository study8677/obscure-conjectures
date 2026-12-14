import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow026
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof026 : fastRootRowOK 26 cuts026=true := by decide +kernel
theorem derivedNumericRowProof026 : rootRowOK 26 cuts026=true :=
  (fast_root_rows_eq 26 cuts026) ▸ fastNumericRowProof026
def fastNumericRow026 : CheckedRow := ⟨certified026,derivedNumericRowProof026⟩
end Recovery1155
