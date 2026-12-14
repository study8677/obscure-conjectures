import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow288
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof288 : fastRootRowOK 288 cuts288=true := by decide +kernel
theorem derivedNumericRowProof288 : rootRowOK 288 cuts288=true :=
  (fast_root_rows_eq 288 cuts288) ▸ fastNumericRowProof288
def fastNumericRow288 : CheckedRow := ⟨certified288,derivedNumericRowProof288⟩
end Recovery1155
