import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow218
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof218 : fastRootRowOK 218 cuts218=true := by decide +kernel
theorem derivedNumericRowProof218 : rootRowOK 218 cuts218=true :=
  (fast_root_rows_eq 218 cuts218) ▸ fastNumericRowProof218
def fastNumericRow218 : CheckedRow := ⟨certified218,derivedNumericRowProof218⟩
end Recovery1155
