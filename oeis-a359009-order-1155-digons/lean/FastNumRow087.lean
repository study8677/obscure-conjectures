import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow087
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof087 : fastRootRowOK 87 cuts087=true := by decide +kernel
theorem derivedNumericRowProof087 : rootRowOK 87 cuts087=true :=
  (fast_root_rows_eq 87 cuts087) ▸ fastNumericRowProof087
def fastNumericRow087 : CheckedRow := ⟨certified087,derivedNumericRowProof087⟩
end Recovery1155
