import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow030
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof030 : fastRootRowOK 30 cuts030=true := by decide +kernel
theorem derivedNumericRowProof030 : rootRowOK 30 cuts030=true :=
  (fast_root_rows_eq 30 cuts030) ▸ fastNumericRowProof030
def fastNumericRow030 : CheckedRow := ⟨certified030,derivedNumericRowProof030⟩
end Recovery1155
