import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow335
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof335 : fastRootRowOK 335 cuts335=true := by decide +kernel
theorem derivedNumericRowProof335 : rootRowOK 335 cuts335=true :=
  (fast_root_rows_eq 335 cuts335) ▸ fastNumericRowProof335
def fastNumericRow335 : CheckedRow := ⟨certified335,derivedNumericRowProof335⟩
end Recovery1155
