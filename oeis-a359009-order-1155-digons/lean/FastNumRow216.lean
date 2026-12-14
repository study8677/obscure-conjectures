import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow216
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof216 : fastRootRowOK 216 cuts216=true := by decide +kernel
theorem derivedNumericRowProof216 : rootRowOK 216 cuts216=true :=
  (fast_root_rows_eq 216 cuts216) ▸ fastNumericRowProof216
def fastNumericRow216 : CheckedRow := ⟨certified216,derivedNumericRowProof216⟩
end Recovery1155
