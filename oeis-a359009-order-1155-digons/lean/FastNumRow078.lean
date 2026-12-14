import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow078
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof078 : fastRootRowOK 78 cuts078=true := by decide +kernel
theorem derivedNumericRowProof078 : rootRowOK 78 cuts078=true :=
  (fast_root_rows_eq 78 cuts078) ▸ fastNumericRowProof078
def fastNumericRow078 : CheckedRow := ⟨certified078,derivedNumericRowProof078⟩
end Recovery1155
