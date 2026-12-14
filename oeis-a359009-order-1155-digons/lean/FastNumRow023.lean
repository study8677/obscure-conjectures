import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow023
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof023 : fastRootRowOK 23 cuts023=true := by decide +kernel
theorem derivedNumericRowProof023 : rootRowOK 23 cuts023=true :=
  (fast_root_rows_eq 23 cuts023) ▸ fastNumericRowProof023
def fastNumericRow023 : CheckedRow := ⟨certified023,derivedNumericRowProof023⟩
end Recovery1155
