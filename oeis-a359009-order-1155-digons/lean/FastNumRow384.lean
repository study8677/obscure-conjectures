import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow384
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof384 : fastRootRowOK 384 cuts384=true := by decide +kernel
theorem derivedNumericRowProof384 : rootRowOK 384 cuts384=true :=
  (fast_root_rows_eq 384 cuts384) ▸ fastNumericRowProof384
def fastNumericRow384 : CheckedRow := ⟨certified384,derivedNumericRowProof384⟩
end Recovery1155
