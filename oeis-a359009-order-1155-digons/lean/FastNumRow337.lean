import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow337
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof337 : fastRootRowOK 337 cuts337=true := by decide +kernel
theorem derivedNumericRowProof337 : rootRowOK 337 cuts337=true :=
  (fast_root_rows_eq 337 cuts337) ▸ fastNumericRowProof337
def fastNumericRow337 : CheckedRow := ⟨certified337,derivedNumericRowProof337⟩
end Recovery1155
