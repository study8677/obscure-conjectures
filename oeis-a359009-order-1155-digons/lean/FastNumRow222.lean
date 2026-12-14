import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow222
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof222 : fastRootRowOK 222 cuts222=true := by decide +kernel
theorem derivedNumericRowProof222 : rootRowOK 222 cuts222=true :=
  (fast_root_rows_eq 222 cuts222) ▸ fastNumericRowProof222
def fastNumericRow222 : CheckedRow := ⟨certified222,derivedNumericRowProof222⟩
end Recovery1155
