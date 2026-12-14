import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow535
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof535 : fastRootRowOK 535 cuts535=true := by decide +kernel
theorem derivedNumericRowProof535 : rootRowOK 535 cuts535=true :=
  (fast_root_rows_eq 535 cuts535) ▸ fastNumericRowProof535
def fastNumericRow535 : CheckedRow := ⟨certified535,derivedNumericRowProof535⟩
end Recovery1155
