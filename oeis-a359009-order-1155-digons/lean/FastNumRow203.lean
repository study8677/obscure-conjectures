import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow203
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof203 : fastRootRowOK 203 cuts203=true := by decide +kernel
theorem derivedNumericRowProof203 : rootRowOK 203 cuts203=true :=
  (fast_root_rows_eq 203 cuts203) ▸ fastNumericRowProof203
def fastNumericRow203 : CheckedRow := ⟨certified203,derivedNumericRowProof203⟩
end Recovery1155
