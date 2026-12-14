import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow128
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof128 : fastRootRowOK 128 cuts128=true := by decide +kernel
theorem derivedNumericRowProof128 : rootRowOK 128 cuts128=true :=
  (fast_root_rows_eq 128 cuts128) ▸ fastNumericRowProof128
def fastNumericRow128 : CheckedRow := ⟨certified128,derivedNumericRowProof128⟩
end Recovery1155
