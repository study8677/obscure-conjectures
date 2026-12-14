import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow401
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof401 : fastRootRowOK 401 cuts401=true := by decide +kernel
theorem derivedNumericRowProof401 : rootRowOK 401 cuts401=true :=
  (fast_root_rows_eq 401 cuts401) ▸ fastNumericRowProof401
def fastNumericRow401 : CheckedRow := ⟨certified401,derivedNumericRowProof401⟩
end Recovery1155
