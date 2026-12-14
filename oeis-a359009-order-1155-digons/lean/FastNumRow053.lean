import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow053
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof053 : fastRootRowOK 53 cuts053=true := by decide +kernel
theorem derivedNumericRowProof053 : rootRowOK 53 cuts053=true :=
  (fast_root_rows_eq 53 cuts053) ▸ fastNumericRowProof053
def fastNumericRow053 : CheckedRow := ⟨certified053,derivedNumericRowProof053⟩
end Recovery1155
