import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow064
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof064 : fastRootRowOK 64 cuts064=true := by decide +kernel
theorem derivedNumericRowProof064 : rootRowOK 64 cuts064=true :=
  (fast_root_rows_eq 64 cuts064) ▸ fastNumericRowProof064
def fastNumericRow064 : CheckedRow := ⟨certified064,derivedNumericRowProof064⟩
end Recovery1155
