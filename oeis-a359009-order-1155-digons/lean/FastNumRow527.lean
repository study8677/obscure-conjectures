import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow527
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof527 : fastRootRowOK 527 cuts527=true := by decide +kernel
theorem derivedNumericRowProof527 : rootRowOK 527 cuts527=true :=
  (fast_root_rows_eq 527 cuts527) ▸ fastNumericRowProof527
def fastNumericRow527 : CheckedRow := ⟨certified527,derivedNumericRowProof527⟩
end Recovery1155
