import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow322
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof322 : fastRootRowOK 322 cuts322=true := by decide +kernel
theorem derivedNumericRowProof322 : rootRowOK 322 cuts322=true :=
  (fast_root_rows_eq 322 cuts322) ▸ fastNumericRowProof322
def fastNumericRow322 : CheckedRow := ⟨certified322,derivedNumericRowProof322⟩
end Recovery1155
