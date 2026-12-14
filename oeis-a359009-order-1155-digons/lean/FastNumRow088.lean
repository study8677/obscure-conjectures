import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow088
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof088 : fastRootRowOK 88 cuts088=true := by decide +kernel
theorem derivedNumericRowProof088 : rootRowOK 88 cuts088=true :=
  (fast_root_rows_eq 88 cuts088) ▸ fastNumericRowProof088
def fastNumericRow088 : CheckedRow := ⟨certified088,derivedNumericRowProof088⟩
end Recovery1155
