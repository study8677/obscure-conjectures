import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow343
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof343 : fastRootRowOK 343 cuts343=true := by decide +kernel
theorem derivedNumericRowProof343 : rootRowOK 343 cuts343=true :=
  (fast_root_rows_eq 343 cuts343) ▸ fastNumericRowProof343
def fastNumericRow343 : CheckedRow := ⟨certified343,derivedNumericRowProof343⟩
end Recovery1155
