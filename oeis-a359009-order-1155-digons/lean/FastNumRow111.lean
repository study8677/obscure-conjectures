import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow111
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof111 : fastRootRowOK 111 cuts111=true := by decide +kernel
theorem derivedNumericRowProof111 : rootRowOK 111 cuts111=true :=
  (fast_root_rows_eq 111 cuts111) ▸ fastNumericRowProof111
def fastNumericRow111 : CheckedRow := ⟨certified111,derivedNumericRowProof111⟩
end Recovery1155
