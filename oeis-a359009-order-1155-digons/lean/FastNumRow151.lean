import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow151
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof151 : fastRootRowOK 151 cuts151=true := by decide +kernel
theorem derivedNumericRowProof151 : rootRowOK 151 cuts151=true :=
  (fast_root_rows_eq 151 cuts151) ▸ fastNumericRowProof151
def fastNumericRow151 : CheckedRow := ⟨certified151,derivedNumericRowProof151⟩
end Recovery1155
