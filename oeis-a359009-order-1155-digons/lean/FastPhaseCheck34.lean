import FastPhase1155
namespace Recovery1155
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem fastPhasePass34 : (List.range' 1088 32).all
  (fun j=>decide (fastPhase1155 j=cachedPhaseRaw j))=true := by decide +kernel
end Recovery1155
