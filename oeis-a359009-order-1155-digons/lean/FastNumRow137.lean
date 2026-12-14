import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow137
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof137 : fastRootRowOK 137 cuts137=true := by decide +kernel
theorem derivedNumericRowProof137 : rootRowOK 137 cuts137=true :=
  (fast_root_rows_eq 137 cuts137) ▸ fastNumericRowProof137
def fastNumericRow137 : CheckedRow := ⟨certified137,derivedNumericRowProof137⟩
end Recovery1155
