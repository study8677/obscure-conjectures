import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow182
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof182 : fastRootRowOK 182 cuts182=true := by decide +kernel
theorem derivedNumericRowProof182 : rootRowOK 182 cuts182=true :=
  (fast_root_rows_eq 182 cuts182) ▸ fastNumericRowProof182
def fastNumericRow182 : CheckedRow := ⟨certified182,derivedNumericRowProof182⟩
end Recovery1155
