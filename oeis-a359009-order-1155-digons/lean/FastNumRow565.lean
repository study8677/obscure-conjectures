import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow565
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof565 : fastRootRowOK 565 cuts565=true := by decide +kernel
theorem derivedNumericRowProof565 : rootRowOK 565 cuts565=true :=
  (fast_root_rows_eq 565 cuts565) ▸ fastNumericRowProof565
def fastNumericRow565 : CheckedRow := ⟨certified565,derivedNumericRowProof565⟩
end Recovery1155
