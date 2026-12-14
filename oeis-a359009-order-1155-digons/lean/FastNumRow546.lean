import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow546
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof546 : fastRootRowOK 546 cuts546=true := by decide +kernel
theorem derivedNumericRowProof546 : rootRowOK 546 cuts546=true :=
  (fast_root_rows_eq 546 cuts546) ▸ fastNumericRowProof546
def fastNumericRow546 : CheckedRow := ⟨certified546,derivedNumericRowProof546⟩
end Recovery1155
