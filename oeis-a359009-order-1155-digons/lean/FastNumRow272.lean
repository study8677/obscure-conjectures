import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow272
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof272 : fastRootRowOK 272 cuts272=true := by decide +kernel
theorem derivedNumericRowProof272 : rootRowOK 272 cuts272=true :=
  (fast_root_rows_eq 272 cuts272) ▸ fastNumericRowProof272
def fastNumericRow272 : CheckedRow := ⟨certified272,derivedNumericRowProof272⟩
end Recovery1155
