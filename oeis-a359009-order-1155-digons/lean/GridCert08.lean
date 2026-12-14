import GridWitness1155
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def gridPart08 : List GridWitness1155 := [⟨112,435,412,0,112,251,686,true,false,356,821⟩,⟨114,320,262,0,114,159,479,false,false,749,748⟩,⟨114,360,301,0,114,178,538,false,false,772,771⟩,⟨115,380,88,0,115,336,1111,false,false,785,207⟩,⟨118,245,54,0,118,236,1146,false,false,708,130⟩,⟨119,230,196,0,119,141,371,false,false,700,699⟩]
theorem gridCheck08 : gridPart08.all GridWitness1155.ok=true := by decide +kernel
end Recovery1155
