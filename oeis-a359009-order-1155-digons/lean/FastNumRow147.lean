import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow147
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof147 : fastRootRowOK 147 cuts147=true := by decide +kernel
theorem derivedNumericRowProof147 : rootRowOK 147 cuts147=true :=
  (fast_root_rows_eq 147 cuts147) ▸ fastNumericRowProof147
def fastNumericRow147 : CheckedRow := ⟨certified147,derivedNumericRowProof147⟩
end Recovery1155
