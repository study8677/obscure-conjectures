import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow286
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof286 : fastRootRowOK 286 cuts286=true := by decide +kernel
theorem derivedNumericRowProof286 : rootRowOK 286 cuts286=true :=
  (fast_root_rows_eq 286 cuts286) ▸ fastNumericRowProof286
def fastNumericRow286 : CheckedRow := ⟨certified286,derivedNumericRowProof286⟩
end Recovery1155
