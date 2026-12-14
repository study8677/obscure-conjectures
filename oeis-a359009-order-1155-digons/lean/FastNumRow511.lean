import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow511
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof511 : fastRootRowOK 511 cuts511=true := by decide +kernel
theorem derivedNumericRowProof511 : rootRowOK 511 cuts511=true :=
  (fast_root_rows_eq 511 cuts511) ▸ fastNumericRowProof511
def fastNumericRow511 : CheckedRow := ⟨certified511,derivedNumericRowProof511⟩
end Recovery1155
