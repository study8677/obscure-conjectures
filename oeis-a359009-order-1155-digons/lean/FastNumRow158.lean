import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow158
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof158 : fastRootRowOK 158 cuts158=true := by decide +kernel
theorem derivedNumericRowProof158 : rootRowOK 158 cuts158=true :=
  (fast_root_rows_eq 158 cuts158) ▸ fastNumericRowProof158
def fastNumericRow158 : CheckedRow := ⟨certified158,derivedNumericRowProof158⟩
end Recovery1155
