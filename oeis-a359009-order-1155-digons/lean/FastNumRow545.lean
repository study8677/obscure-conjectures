import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow545
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof545 : fastRootRowOK 545 cuts545=true := by decide +kernel
theorem derivedNumericRowProof545 : rootRowOK 545 cuts545=true :=
  (fast_root_rows_eq 545 cuts545) ▸ fastNumericRowProof545
def fastNumericRow545 : CheckedRow := ⟨certified545,derivedNumericRowProof545⟩
end Recovery1155
