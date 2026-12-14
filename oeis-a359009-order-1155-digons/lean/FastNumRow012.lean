import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow012
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof012 : fastRootRowOK 12 cuts012=true := by decide +kernel
theorem derivedNumericRowProof012 : rootRowOK 12 cuts012=true :=
  (fast_root_rows_eq 12 cuts012) ▸ fastNumericRowProof012
def fastNumericRow012 : CheckedRow := ⟨certified012,derivedNumericRowProof012⟩
end Recovery1155
