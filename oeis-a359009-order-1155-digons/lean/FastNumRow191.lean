import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow191
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof191 : fastRootRowOK 191 cuts191=true := by decide +kernel
theorem derivedNumericRowProof191 : rootRowOK 191 cuts191=true :=
  (fast_root_rows_eq 191 cuts191) ▸ fastNumericRowProof191
def fastNumericRow191 : CheckedRow := ⟨certified191,derivedNumericRowProof191⟩
end Recovery1155
