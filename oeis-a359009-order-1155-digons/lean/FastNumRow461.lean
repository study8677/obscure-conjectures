import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow461
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof461 : fastRootRowOK 461 cuts461=true := by decide +kernel
theorem derivedNumericRowProof461 : rootRowOK 461 cuts461=true :=
  (fast_root_rows_eq 461 cuts461) ▸ fastNumericRowProof461
def fastNumericRow461 : CheckedRow := ⟨certified461,derivedNumericRowProof461⟩
end Recovery1155
