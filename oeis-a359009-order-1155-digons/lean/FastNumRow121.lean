import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow121
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof121 : fastRootRowOK 121 cuts121=true := by decide +kernel
theorem derivedNumericRowProof121 : rootRowOK 121 cuts121=true :=
  (fast_root_rows_eq 121 cuts121) ▸ fastNumericRowProof121
def fastNumericRow121 : CheckedRow := ⟨certified121,derivedNumericRowProof121⟩
end Recovery1155
