import GridWitness1155
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def gridPart27 : List GridWitness1155 := [⟨280,290,1,0,280,286,1151,false,false,830,252⟩]
theorem gridCheck27 : gridPart27.all GridWitness1155.ok=true := by decide +kernel
end Recovery1155
