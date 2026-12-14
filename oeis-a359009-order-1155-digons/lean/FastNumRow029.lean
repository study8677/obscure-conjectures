import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow029
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof029 : fastRootRowOK 29 cuts029=true := by decide +kernel
theorem derivedNumericRowProof029 : rootRowOK 29 cuts029=true :=
  (fast_root_rows_eq 29 cuts029) ▸ fastNumericRowProof029
def fastNumericRow029 : CheckedRow := ⟨certified029,derivedNumericRowProof029⟩
end Recovery1155
