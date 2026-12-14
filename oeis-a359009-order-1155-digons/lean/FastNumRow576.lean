import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow576
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof576 : fastRootRowOK 576 cuts576=true := by decide +kernel
theorem derivedNumericRowProof576 : rootRowOK 576 cuts576=true :=
  (fast_root_rows_eq 576 cuts576) ▸ fastNumericRowProof576
def fastNumericRow576 : CheckedRow := ⟨certified576,derivedNumericRowProof576⟩
end Recovery1155
