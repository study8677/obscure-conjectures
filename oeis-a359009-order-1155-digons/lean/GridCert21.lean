import GridWitness1155
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def gridPart21 : List GridWitness1155 := [⟨223,334,454,0,223,399,733,false,false,814,813⟩,⟨224,246,308,0,224,297,543,false,false,735,734⟩,⟨225,232,293,0,225,290,522,false,false,725,724⟩,⟨227,292,374,0,227,342,634,false,false,773,772⟩,⟨228,338,485,0,228,430,768,false,false,827,826⟩,⟨230,263,336,0,230,320,583,false,false,751,750⟩]
theorem gridCheck21 : gridPart21.all GridWitness1155.ok=true := by decide +kernel
end Recovery1155
