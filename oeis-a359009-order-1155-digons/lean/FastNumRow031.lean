import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow031
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof031 : fastRootRowOK 31 cuts031=true := by decide +kernel
theorem derivedNumericRowProof031 : rootRowOK 31 cuts031=true :=
  (fast_root_rows_eq 31 cuts031) ▸ fastNumericRowProof031
def fastNumericRow031 : CheckedRow := ⟨certified031,derivedNumericRowProof031⟩
end Recovery1155
