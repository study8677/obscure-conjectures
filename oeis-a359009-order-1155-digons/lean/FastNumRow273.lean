import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow273
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof273 : fastRootRowOK 273 cuts273=true := by decide +kernel
theorem derivedNumericRowProof273 : rootRowOK 273 cuts273=true :=
  (fast_root_rows_eq 273 cuts273) ▸ fastNumericRowProof273
def fastNumericRow273 : CheckedRow := ⟨certified273,derivedNumericRowProof273⟩
end Recovery1155
