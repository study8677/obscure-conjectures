import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow189
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof189 : fastRootRowOK 189 cuts189=true := by decide +kernel
theorem derivedNumericRowProof189 : rootRowOK 189 cuts189=true :=
  (fast_root_rows_eq 189 cuts189) ▸ fastNumericRowProof189
def fastNumericRow189 : CheckedRow := ⟨certified189,derivedNumericRowProof189⟩
end Recovery1155
