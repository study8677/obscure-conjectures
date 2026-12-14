import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow103
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof103 : fastRootRowOK 103 cuts103=true := by decide +kernel
theorem derivedNumericRowProof103 : rootRowOK 103 cuts103=true :=
  (fast_root_rows_eq 103 cuts103) ▸ fastNumericRowProof103
def fastNumericRow103 : CheckedRow := ⟨certified103,derivedNumericRowProof103⟩
end Recovery1155
