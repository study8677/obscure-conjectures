import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow470
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof470 : fastRootRowOK 470 cuts470=true := by decide +kernel
theorem derivedNumericRowProof470 : rootRowOK 470 cuts470=true :=
  (fast_root_rows_eq 470 cuts470) ▸ fastNumericRowProof470
def fastNumericRow470 : CheckedRow := ⟨certified470,derivedNumericRowProof470⟩
end Recovery1155
