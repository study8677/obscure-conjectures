import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow221
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof221 : fastRootRowOK 221 cuts221=true := by decide +kernel
theorem derivedNumericRowProof221 : rootRowOK 221 cuts221=true :=
  (fast_root_rows_eq 221 cuts221) ▸ fastNumericRowProof221
def fastNumericRow221 : CheckedRow := ⟨certified221,derivedNumericRowProof221⟩
end Recovery1155
