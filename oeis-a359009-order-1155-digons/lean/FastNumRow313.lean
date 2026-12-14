import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow313
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof313 : fastRootRowOK 313 cuts313=true := by decide +kernel
theorem derivedNumericRowProof313 : rootRowOK 313 cuts313=true :=
  (fast_root_rows_eq 313 cuts313) ▸ fastNumericRowProof313
def fastNumericRow313 : CheckedRow := ⟨certified313,derivedNumericRowProof313⟩
end Recovery1155
