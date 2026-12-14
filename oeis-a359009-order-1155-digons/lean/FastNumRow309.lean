import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow309
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof309 : fastRootRowOK 309 cuts309=true := by decide +kernel
theorem derivedNumericRowProof309 : rootRowOK 309 cuts309=true :=
  (fast_root_rows_eq 309 cuts309) ▸ fastNumericRowProof309
def fastNumericRow309 : CheckedRow := ⟨certified309,derivedNumericRowProof309⟩
end Recovery1155
