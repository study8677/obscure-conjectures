import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow213
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof213 : fastRootRowOK 213 cuts213=true := by decide +kernel
theorem derivedNumericRowProof213 : rootRowOK 213 cuts213=true :=
  (fast_root_rows_eq 213 cuts213) ▸ fastNumericRowProof213
def fastNumericRow213 : CheckedRow := ⟨certified213,derivedNumericRowProof213⟩
end Recovery1155
