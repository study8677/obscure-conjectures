import GridWitness1155
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def gridPart18 : List GridWitness1155 := [⟨190,386,543,0,190,445,831,false,false,854,853⟩,⟨191,287,316,0,191,268,555,false,false,751,750⟩,⟨191,375,483,0,191,391,766,false,false,831,830⟩,⟨192,382,525,0,192,430,812,false,false,847,846⟩,⟨194,381,11,0,194,299,1073,false,false,850,272⟩,⟨202,360,469,0,202,390,750,false,false,824,823⟩]
theorem gridCheck18 : gridPart18.all GridWitness1155.ok=true := by decide +kernel
end Recovery1155
