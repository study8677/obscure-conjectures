import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow262
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof262 : fastRootRowOK 262 cuts262=true := by decide +kernel
theorem derivedNumericRowProof262 : rootRowOK 262 cuts262=true :=
  (fast_root_rows_eq 262 cuts262) ▸ fastNumericRowProof262
def fastNumericRow262 : CheckedRow := ⟨certified262,derivedNumericRowProof262⟩
end Recovery1155
