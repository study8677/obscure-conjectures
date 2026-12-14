import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow091
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof091 : fastRootRowOK 91 cuts091=true := by decide +kernel
theorem derivedNumericRowProof091 : rootRowOK 91 cuts091=true :=
  (fast_root_rows_eq 91 cuts091) ▸ fastNumericRowProof091
def fastNumericRow091 : CheckedRow := ⟨certified091,derivedNumericRowProof091⟩
end Recovery1155
