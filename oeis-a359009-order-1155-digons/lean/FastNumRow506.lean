import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow506
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof506 : fastRootRowOK 506 cuts506=true := by decide +kernel
theorem derivedNumericRowProof506 : rootRowOK 506 cuts506=true :=
  (fast_root_rows_eq 506 cuts506) ▸ fastNumericRowProof506
def fastNumericRow506 : CheckedRow := ⟨certified506,derivedNumericRowProof506⟩
end Recovery1155
