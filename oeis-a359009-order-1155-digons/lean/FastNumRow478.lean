import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow478
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof478 : fastRootRowOK 478 cuts478=true := by decide +kernel
theorem derivedNumericRowProof478 : rootRowOK 478 cuts478=true :=
  (fast_root_rows_eq 478 cuts478) ▸ fastNumericRowProof478
def fastNumericRow478 : CheckedRow := ⟨certified478,derivedNumericRowProof478⟩
end Recovery1155
