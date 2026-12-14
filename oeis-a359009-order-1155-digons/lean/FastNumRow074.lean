import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow074
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof074 : fastRootRowOK 74 cuts074=true := by decide +kernel
theorem derivedNumericRowProof074 : rootRowOK 74 cuts074=true :=
  (fast_root_rows_eq 74 cuts074) ▸ fastNumericRowProof074
def fastNumericRow074 : CheckedRow := ⟨certified074,derivedNumericRowProof074⟩
end Recovery1155
