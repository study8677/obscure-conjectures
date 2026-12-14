import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow169
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof169 : fastRootRowOK 169 cuts169=true := by decide +kernel
theorem derivedNumericRowProof169 : rootRowOK 169 cuts169=true :=
  (fast_root_rows_eq 169 cuts169) ▸ fastNumericRowProof169
def fastNumericRow169 : CheckedRow := ⟨certified169,derivedNumericRowProof169⟩
end Recovery1155
