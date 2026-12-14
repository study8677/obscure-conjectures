import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow355
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof355 : fastRootRowOK 355 cuts355=true := by decide +kernel
theorem derivedNumericRowProof355 : rootRowOK 355 cuts355=true :=
  (fast_root_rows_eq 355 cuts355) ▸ fastNumericRowProof355
def fastNumericRow355 : CheckedRow := ⟨certified355,derivedNumericRowProof355⟩
end Recovery1155
