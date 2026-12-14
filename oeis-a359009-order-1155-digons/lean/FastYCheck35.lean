import FastPhase1155
namespace Recovery1155
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem fastYPass35 : (List.range' 1121 32).all
  (fun j=>decide (0<(fastPhase1155 j).y.lo))=true := by decide +kernel
end Recovery1155
