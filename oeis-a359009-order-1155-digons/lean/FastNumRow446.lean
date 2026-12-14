import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow446
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof446 : fastRootRowOK 446 cuts446=true := by decide +kernel
theorem derivedNumericRowProof446 : rootRowOK 446 cuts446=true :=
  (fast_root_rows_eq 446 cuts446) ▸ fastNumericRowProof446
def fastNumericRow446 : CheckedRow := ⟨certified446,derivedNumericRowProof446⟩
end Recovery1155
