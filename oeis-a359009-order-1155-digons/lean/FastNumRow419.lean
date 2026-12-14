import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow419
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof419 : fastRootRowOK 419 cuts419=true := by decide +kernel
theorem derivedNumericRowProof419 : rootRowOK 419 cuts419=true :=
  (fast_root_rows_eq 419 cuts419) ▸ fastNumericRowProof419
def fastNumericRow419 : CheckedRow := ⟨certified419,derivedNumericRowProof419⟩
end Recovery1155
