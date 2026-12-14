import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow507
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof507 : fastRootRowOK 507 cuts507=true := by decide +kernel
theorem derivedNumericRowProof507 : rootRowOK 507 cuts507=true :=
  (fast_root_rows_eq 507 cuts507) ▸ fastNumericRowProof507
def fastNumericRow507 : CheckedRow := ⟨certified507,derivedNumericRowProof507⟩
end Recovery1155
