import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow101
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof101 : fastRootRowOK 101 cuts101=true := by decide +kernel
theorem derivedNumericRowProof101 : rootRowOK 101 cuts101=true :=
  (fast_root_rows_eq 101 cuts101) ▸ fastNumericRowProof101
def fastNumericRow101 : CheckedRow := ⟨certified101,derivedNumericRowProof101⟩
end Recovery1155
