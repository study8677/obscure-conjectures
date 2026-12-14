import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow529
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof529 : fastRootRowOK 529 cuts529=true := by decide +kernel
theorem derivedNumericRowProof529 : rootRowOK 529 cuts529=true :=
  (fast_root_rows_eq 529 cuts529) ▸ fastNumericRowProof529
def fastNumericRow529 : CheckedRow := ⟨certified529,derivedNumericRowProof529⟩
end Recovery1155
