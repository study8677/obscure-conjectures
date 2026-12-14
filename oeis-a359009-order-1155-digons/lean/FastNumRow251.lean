import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow251
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof251 : fastRootRowOK 251 cuts251=true := by decide +kernel
theorem derivedNumericRowProof251 : rootRowOK 251 cuts251=true :=
  (fast_root_rows_eq 251 cuts251) ▸ fastNumericRowProof251
def fastNumericRow251 : CheckedRow := ⟨certified251,derivedNumericRowProof251⟩
end Recovery1155
