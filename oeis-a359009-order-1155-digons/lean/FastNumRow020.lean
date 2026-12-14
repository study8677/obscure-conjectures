import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow020
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof020 : fastRootRowOK 20 cuts020=true := by decide +kernel
theorem derivedNumericRowProof020 : rootRowOK 20 cuts020=true :=
  (fast_root_rows_eq 20 cuts020) ▸ fastNumericRowProof020
def fastNumericRow020 : CheckedRow := ⟨certified020,derivedNumericRowProof020⟩
end Recovery1155
