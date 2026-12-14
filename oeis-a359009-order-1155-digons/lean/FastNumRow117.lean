import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow117
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof117 : fastRootRowOK 117 cuts117=true := by decide +kernel
theorem derivedNumericRowProof117 : rootRowOK 117 cuts117=true :=
  (fast_root_rows_eq 117 cuts117) ▸ fastNumericRowProof117
def fastNumericRow117 : CheckedRow := ⟨certified117,derivedNumericRowProof117⟩
end Recovery1155
