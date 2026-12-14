import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow577
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof577 : fastRootRowOK 577 cuts577=true := by decide +kernel
theorem derivedNumericRowProof577 : rootRowOK 577 cuts577=true :=
  (fast_root_rows_eq 577 cuts577) ▸ fastNumericRowProof577
def fastNumericRow577 : CheckedRow := ⟨certified577,derivedNumericRowProof577⟩
end Recovery1155
