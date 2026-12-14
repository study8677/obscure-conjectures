import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow172
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof172 : fastRootRowOK 172 cuts172=true := by decide +kernel
theorem derivedNumericRowProof172 : rootRowOK 172 cuts172=true :=
  (fast_root_rows_eq 172 cuts172) ▸ fastNumericRowProof172
def fastNumericRow172 : CheckedRow := ⟨certified172,derivedNumericRowProof172⟩
end Recovery1155
