import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow043
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof043 : fastRootRowOK 43 cuts043=true := by decide +kernel
theorem derivedNumericRowProof043 : rootRowOK 43 cuts043=true :=
  (fast_root_rows_eq 43 cuts043) ▸ fastNumericRowProof043
def fastNumericRow043 : CheckedRow := ⟨certified043,derivedNumericRowProof043⟩
end Recovery1155
