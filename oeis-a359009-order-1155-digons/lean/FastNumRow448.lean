import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow448
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof448 : fastRootRowOK 448 cuts448=true := by decide +kernel
theorem derivedNumericRowProof448 : rootRowOK 448 cuts448=true :=
  (fast_root_rows_eq 448 cuts448) ▸ fastNumericRowProof448
def fastNumericRow448 : CheckedRow := ⟨certified448,derivedNumericRowProof448⟩
end Recovery1155
