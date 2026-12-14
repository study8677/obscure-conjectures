import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow063
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof063 : fastRootRowOK 63 cuts063=true := by decide +kernel
theorem derivedNumericRowProof063 : rootRowOK 63 cuts063=true :=
  (fast_root_rows_eq 63 cuts063) ▸ fastNumericRowProof063
def fastNumericRow063 : CheckedRow := ⟨certified063,derivedNumericRowProof063⟩
end Recovery1155
