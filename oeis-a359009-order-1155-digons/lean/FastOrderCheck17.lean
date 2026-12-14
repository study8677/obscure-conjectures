import FastPhase1155
namespace Recovery1155
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem fastOrderPass17 : (List.range' 544 32).all
  (fun j=>decide ((fastPhase1155 (j+1)).x.hi<(fastPhase1155 j).x.lo))=true := by decide +kernel
end Recovery1155
