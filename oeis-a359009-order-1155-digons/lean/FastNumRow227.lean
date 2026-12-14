import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow227
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof227 : fastRootRowOK 227 cuts227=true := by decide +kernel
theorem derivedNumericRowProof227 : rootRowOK 227 cuts227=true :=
  (fast_root_rows_eq 227 cuts227) ▸ fastNumericRowProof227
def fastNumericRow227 : CheckedRow := ⟨certified227,derivedNumericRowProof227⟩
end Recovery1155
