import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow129
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof129 : fastRootRowOK 129 cuts129=true := by decide +kernel
theorem derivedNumericRowProof129 : rootRowOK 129 cuts129=true :=
  (fast_root_rows_eq 129 cuts129) ▸ fastNumericRowProof129
def fastNumericRow129 : CheckedRow := ⟨certified129,derivedNumericRowProof129⟩
end Recovery1155
