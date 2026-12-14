import GridWitness1155
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def gridPart01 : List GridWitness1155 := [⟨31,517,362,0,31,119,636,false,false,840,839⟩,⟨33,329,139,0,33,320,1146,false,false,743,165⟩,⟨34,529,414,0,34,167,696,false,false,849,848⟩,⟨36,261,107,0,36,256,1150,false,false,709,131⟩,⟨37,326,193,0,37,49,375,false,false,742,741⟩,⟨39,532,466,0,39,220,752,true,false,316,855⟩]
theorem gridCheck01 : gridPart01.all GridWitness1155.ok=true := by decide +kernel
end Recovery1155
