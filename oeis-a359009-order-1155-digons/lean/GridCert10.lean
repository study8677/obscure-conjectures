import GridWitness1155
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def gridPart10 : List GridWitness1155 := [⟨127,307,264,0,127,174,481,false,false,744,743⟩,⟨129,405,389,0,129,251,656,false,false,808,807⟩,⟨131,444,529,0,131,373,817,false,false,853,852⟩,⟨132,244,217,0,132,161,405,false,false,710,711⟩,⟨132,419,427,0,132,284,703,false,false,821,820⟩,⟨134,210,33,0,134,205,1150,false,false,691,113⟩]
theorem gridCheck10 : gridPart10.all GridWitness1155.ok=true := by decide +kernel
end Recovery1155
