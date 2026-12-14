import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow344
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof344 : fastRootRowOK 344 cuts344=true := by decide +kernel
theorem derivedNumericRowProof344 : rootRowOK 344 cuts344=true :=
  (fast_root_rows_eq 344 cuts344) ▸ fastNumericRowProof344
def fastNumericRow344 : CheckedRow := ⟨certified344,derivedNumericRowProof344⟩
end Recovery1155
