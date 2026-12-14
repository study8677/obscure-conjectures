import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow075
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof075 : fastRootRowOK 75 cuts075=true := by decide +kernel
theorem derivedNumericRowProof075 : rootRowOK 75 cuts075=true :=
  (fast_root_rows_eq 75 cuts075) ▸ fastNumericRowProof075
def fastNumericRow075 : CheckedRow := ⟨certified075,derivedNumericRowProof075⟩
end Recovery1155
