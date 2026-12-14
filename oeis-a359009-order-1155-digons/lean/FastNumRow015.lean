import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow015
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof015 : fastRootRowOK 15 cuts015=true := by decide +kernel
theorem derivedNumericRowProof015 : rootRowOK 15 cuts015=true :=
  (fast_root_rows_eq 15 cuts015) ▸ fastNumericRowProof015
def fastNumericRow015 : CheckedRow := ⟨certified015,derivedNumericRowProof015⟩
end Recovery1155
