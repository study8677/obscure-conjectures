import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow547
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof547 : fastRootRowOK 547 cuts547=true := by decide +kernel
theorem derivedNumericRowProof547 : rootRowOK 547 cuts547=true :=
  (fast_root_rows_eq 547 cuts547) ▸ fastNumericRowProof547
def fastNumericRow547 : CheckedRow := ⟨certified547,derivedNumericRowProof547⟩
end Recovery1155
