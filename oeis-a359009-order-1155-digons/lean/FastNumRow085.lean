import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow085
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof085 : fastRootRowOK 85 cuts085=true := by decide +kernel
theorem derivedNumericRowProof085 : rootRowOK 85 cuts085=true :=
  (fast_root_rows_eq 85 cuts085) ▸ fastNumericRowProof085
def fastNumericRow085 : CheckedRow := ⟨certified085,derivedNumericRowProof085⟩
end Recovery1155
