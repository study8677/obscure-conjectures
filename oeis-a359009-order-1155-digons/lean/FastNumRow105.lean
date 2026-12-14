import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow105
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof105 : fastRootRowOK 105 cuts105=true := by decide +kernel
theorem derivedNumericRowProof105 : rootRowOK 105 cuts105=true :=
  (fast_root_rows_eq 105 cuts105) ▸ fastNumericRowProof105
def fastNumericRow105 : CheckedRow := ⟨certified105,derivedNumericRowProof105⟩
end Recovery1155
