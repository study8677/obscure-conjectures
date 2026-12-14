import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow345
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof345 : fastRootRowOK 345 cuts345=true := by decide +kernel
theorem derivedNumericRowProof345 : rootRowOK 345 cuts345=true :=
  (fast_root_rows_eq 345 cuts345) ▸ fastNumericRowProof345
def fastNumericRow345 : CheckedRow := ⟨certified345,derivedNumericRowProof345⟩
end Recovery1155
