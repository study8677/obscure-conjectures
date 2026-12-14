import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow447
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof447 : fastRootRowOK 447 cuts447=true := by decide +kernel
theorem derivedNumericRowProof447 : rootRowOK 447 cuts447=true :=
  (fast_root_rows_eq 447 cuts447) ▸ fastNumericRowProof447
def fastNumericRow447 : CheckedRow := ⟨certified447,derivedNumericRowProof447⟩
end Recovery1155
