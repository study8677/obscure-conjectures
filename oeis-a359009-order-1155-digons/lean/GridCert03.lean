import GridWitness1155
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def gridPart03 : List GridWitness1155 := [⟨60,219,147,0,60,68,287,false,false,689,688⟩,⟨60,406,276,0,60,103,509,true,false,268,786⟩,⟨64,279,186,0,64,79,358,false,false,720,719⟩,⟨67,488,102,0,67,380,1047,false,false,836,259⟩,⟨68,420,133,0,68,377,1112,false,true,795,863⟩,⟨69,504,500,0,69,283,787,false,false,854,855⟩]
theorem gridCheck03 : gridPart03.all GridWitness1155.ok=true := by decide +kernel
end Recovery1155
