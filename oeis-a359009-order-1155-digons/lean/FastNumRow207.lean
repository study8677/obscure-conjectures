import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow207
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof207 : fastRootRowOK 207 cuts207=true := by decide +kernel
theorem derivedNumericRowProof207 : rootRowOK 207 cuts207=true :=
  (fast_root_rows_eq 207 cuts207) ▸ fastNumericRowProof207
def fastNumericRow207 : CheckedRow := ⟨certified207,derivedNumericRowProof207⟩
end Recovery1155
