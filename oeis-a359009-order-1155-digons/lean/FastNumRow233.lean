import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow233
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof233 : fastRootRowOK 233 cuts233=true := by decide +kernel
theorem derivedNumericRowProof233 : rootRowOK 233 cuts233=true :=
  (fast_root_rows_eq 233 cuts233) ▸ fastNumericRowProof233
def fastNumericRow233 : CheckedRow := ⟨certified233,derivedNumericRowProof233⟩
end Recovery1155
