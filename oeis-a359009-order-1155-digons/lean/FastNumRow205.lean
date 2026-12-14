import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow205
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof205 : fastRootRowOK 205 cuts205=true := by decide +kernel
theorem derivedNumericRowProof205 : rootRowOK 205 cuts205=true :=
  (fast_root_rows_eq 205 cuts205) ▸ fastNumericRowProof205
def fastNumericRow205 : CheckedRow := ⟨certified205,derivedNumericRowProof205⟩
end Recovery1155
