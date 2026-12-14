import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow153
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof153 : fastRootRowOK 153 cuts153=true := by decide +kernel
theorem derivedNumericRowProof153 : rootRowOK 153 cuts153=true :=
  (fast_root_rows_eq 153 cuts153) ▸ fastNumericRowProof153
def fastNumericRow153 : CheckedRow := ⟨certified153,derivedNumericRowProof153⟩
end Recovery1155
