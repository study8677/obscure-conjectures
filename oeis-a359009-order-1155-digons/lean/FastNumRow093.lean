import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow093
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof093 : fastRootRowOK 93 cuts093=true := by decide +kernel
theorem derivedNumericRowProof093 : rootRowOK 93 cuts093=true :=
  (fast_root_rows_eq 93 cuts093) ▸ fastNumericRowProof093
def fastNumericRow093 : CheckedRow := ⟨certified093,derivedNumericRowProof093⟩
end Recovery1155
