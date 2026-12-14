import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow490
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof490 : fastRootRowOK 490 cuts490=true := by decide +kernel
theorem derivedNumericRowProof490 : rootRowOK 490 cuts490=true :=
  (fast_root_rows_eq 490 cuts490) ▸ fastNumericRowProof490
def fastNumericRow490 : CheckedRow := ⟨certified490,derivedNumericRowProof490⟩
end Recovery1155
