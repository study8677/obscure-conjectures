import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow242
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof242 : fastRootRowOK 242 cuts242=true := by decide +kernel
theorem derivedNumericRowProof242 : rootRowOK 242 cuts242=true :=
  (fast_root_rows_eq 242 cuts242) ▸ fastNumericRowProof242
def fastNumericRow242 : CheckedRow := ⟨certified242,derivedNumericRowProof242⟩
end Recovery1155
