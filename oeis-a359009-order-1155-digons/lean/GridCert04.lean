import GridWitness1155
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def gridPart04 : List GridWitness1155 := [⟨70,507,551,0,70,333,840,false,false,862,861⟩,⟨74,353,247,0,74,108,461,false,false,760,761⟩,⟨77,390,283,0,77,127,517,false,false,780,779⟩,⟨78,83,82,0,78,80,163,false,false,620,619⟩,⟨81,438,347,0,81,169,607,false,false,809,808⟩,⟨81,494,34,0,81,322,983,false,false,856,279⟩]
theorem gridCheck04 : gridPart04.all GridWitness1155.ok=true := by decide +kernel
end Recovery1155
