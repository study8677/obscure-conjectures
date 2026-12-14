import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow328
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof328 : fastRootRowOK 328 cuts328=true := by decide +kernel
theorem derivedNumericRowProof328 : rootRowOK 328 cuts328=true :=
  (fast_root_rows_eq 328 cuts328) ▸ fastNumericRowProof328
def fastNumericRow328 : CheckedRow := ⟨certified328,derivedNumericRowProof328⟩
end Recovery1155
