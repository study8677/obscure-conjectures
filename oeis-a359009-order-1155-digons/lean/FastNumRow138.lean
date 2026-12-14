import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow138
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof138 : fastRootRowOK 138 cuts138=true := by decide +kernel
theorem derivedNumericRowProof138 : rootRowOK 138 cuts138=true :=
  (fast_root_rows_eq 138 cuts138) ▸ fastNumericRowProof138
def fastNumericRow138 : CheckedRow := ⟨certified138,derivedNumericRowProof138⟩
end Recovery1155
