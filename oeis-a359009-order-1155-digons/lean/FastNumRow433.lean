import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow433
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof433 : fastRootRowOK 433 cuts433=true := by decide +kernel
theorem derivedNumericRowProof433 : rootRowOK 433 cuts433=true :=
  (fast_root_rows_eq 433 cuts433) ▸ fastNumericRowProof433
def fastNumericRow433 : CheckedRow := ⟨certified433,derivedNumericRowProof433⟩
end Recovery1155
