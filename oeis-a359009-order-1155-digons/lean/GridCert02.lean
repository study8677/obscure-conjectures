import GridWitness1155
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def gridPart02 : List GridWitness1155 := [⟨43,533,524,0,43,279,812,false,false,861,862⟩,⟨47,181,118,0,47,51,232,false,false,669,668⟩,⟨49,522,76,0,49,362,995,false,false,853,276⟩,⟨51,452,309,0,51,109,561,false,false,809,808⟩,⟨58,507,90,0,58,373,1021,false,false,846,269⟩,⟨59,419,287,0,59,107,526,false,false,792,791⟩]
theorem gridCheck02 : gridPart02.all GridWitness1155.ok=true := by decide +kernel
end Recovery1155
