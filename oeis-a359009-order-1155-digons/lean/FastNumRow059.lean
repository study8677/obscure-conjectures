import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow059
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof059 : fastRootRowOK 59 cuts059=true := by decide +kernel
theorem derivedNumericRowProof059 : rootRowOK 59 cuts059=true :=
  (fast_root_rows_eq 59 cuts059) ▸ fastNumericRowProof059
def fastNumericRow059 : CheckedRow := ⟨certified059,derivedNumericRowProof059⟩
end Recovery1155
