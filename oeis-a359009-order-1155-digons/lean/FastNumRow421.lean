import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow421
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof421 : fastRootRowOK 421 cuts421=true := by decide +kernel
theorem derivedNumericRowProof421 : rootRowOK 421 cuts421=true :=
  (fast_root_rows_eq 421 cuts421) ▸ fastNumericRowProof421
def fastNumericRow421 : CheckedRow := ⟨certified421,derivedNumericRowProof421⟩
end Recovery1155
