import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow226
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof226 : fastRootRowOK 226 cuts226=true := by decide +kernel
theorem derivedNumericRowProof226 : rootRowOK 226 cuts226=true :=
  (fast_root_rows_eq 226 cuts226) ▸ fastNumericRowProof226
def fastNumericRow226 : CheckedRow := ⟨certified226,derivedNumericRowProof226⟩
end Recovery1155
