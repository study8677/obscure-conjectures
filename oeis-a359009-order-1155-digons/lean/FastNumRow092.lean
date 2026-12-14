import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow092
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof092 : fastRootRowOK 92 cuts092=true := by decide +kernel
theorem derivedNumericRowProof092 : rootRowOK 92 cuts092=true :=
  (fast_root_rows_eq 92 cuts092) ▸ fastNumericRowProof092
def fastNumericRow092 : CheckedRow := ⟨certified092,derivedNumericRowProof092⟩
end Recovery1155
