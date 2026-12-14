import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow032
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof032 : fastRootRowOK 32 cuts032=true := by decide +kernel
theorem derivedNumericRowProof032 : rootRowOK 32 cuts032=true :=
  (fast_root_rows_eq 32 cuts032) ▸ fastNumericRowProof032
def fastNumericRow032 : CheckedRow := ⟨certified032,derivedNumericRowProof032⟩
end Recovery1155
