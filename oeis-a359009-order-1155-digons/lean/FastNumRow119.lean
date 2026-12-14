import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow119
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof119 : fastRootRowOK 119 cuts119=true := by decide +kernel
theorem derivedNumericRowProof119 : rootRowOK 119 cuts119=true :=
  (fast_root_rows_eq 119 cuts119) ▸ fastNumericRowProof119
def fastNumericRow119 : CheckedRow := ⟨certified119,derivedNumericRowProof119⟩
end Recovery1155
