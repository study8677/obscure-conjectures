import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow055
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof055 : fastRootRowOK 55 cuts055=true := by decide +kernel
theorem derivedNumericRowProof055 : rootRowOK 55 cuts055=true :=
  (fast_root_rows_eq 55 cuts055) ▸ fastNumericRowProof055
def fastNumericRow055 : CheckedRow := ⟨certified055,derivedNumericRowProof055⟩
end Recovery1155
