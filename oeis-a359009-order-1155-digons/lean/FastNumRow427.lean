import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow427
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof427 : fastRootRowOK 427 cuts427=true := by decide +kernel
theorem derivedNumericRowProof427 : rootRowOK 427 cuts427=true :=
  (fast_root_rows_eq 427 cuts427) ▸ fastNumericRowProof427
def fastNumericRow427 : CheckedRow := ⟨certified427,derivedNumericRowProof427⟩
end Recovery1155
