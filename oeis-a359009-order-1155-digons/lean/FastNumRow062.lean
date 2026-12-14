import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow062
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof062 : fastRootRowOK 62 cuts062=true := by decide +kernel
theorem derivedNumericRowProof062 : rootRowOK 62 cuts062=true :=
  (fast_root_rows_eq 62 cuts062) ▸ fastNumericRowProof062
def fastNumericRow062 : CheckedRow := ⟨certified062,derivedNumericRowProof062⟩
end Recovery1155
