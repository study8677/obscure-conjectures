import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow406
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof406 : fastRootRowOK 406 cuts406=true := by decide +kernel
theorem derivedNumericRowProof406 : rootRowOK 406 cuts406=true :=
  (fast_root_rows_eq 406 cuts406) ▸ fastNumericRowProof406
def fastNumericRow406 : CheckedRow := ⟨certified406,derivedNumericRowProof406⟩
end Recovery1155
