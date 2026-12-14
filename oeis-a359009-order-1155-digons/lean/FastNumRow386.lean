import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow386
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof386 : fastRootRowOK 386 cuts386=true := by decide +kernel
theorem derivedNumericRowProof386 : rootRowOK 386 cuts386=true :=
  (fast_root_rows_eq 386 cuts386) ▸ fastNumericRowProof386
def fastNumericRow386 : CheckedRow := ⟨certified386,derivedNumericRowProof386⟩
end Recovery1155
