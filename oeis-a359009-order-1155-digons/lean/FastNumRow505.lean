import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow505
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof505 : fastRootRowOK 505 cuts505=true := by decide +kernel
theorem derivedNumericRowProof505 : rootRowOK 505 cuts505=true :=
  (fast_root_rows_eq 505 cuts505) ▸ fastNumericRowProof505
def fastNumericRow505 : CheckedRow := ⟨certified505,derivedNumericRowProof505⟩
end Recovery1155
