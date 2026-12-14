import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow114
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof114 : fastRootRowOK 114 cuts114=true := by decide +kernel
theorem derivedNumericRowProof114 : rootRowOK 114 cuts114=true :=
  (fast_root_rows_eq 114 cuts114) ▸ fastNumericRowProof114
def fastNumericRow114 : CheckedRow := ⟨certified114,derivedNumericRowProof114⟩
end Recovery1155
