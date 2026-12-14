import GridWitness1155
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def gridPart23 : List GridWitness1155 := [⟨240,336,544,0,240,496,832,false,false,852,853⟩,⟨241,243,325,0,241,324,567,false,false,740,739⟩,⟨241,274,368,0,241,352,626,false,false,766,765⟩,⟨241,296,407,0,241,380,676,false,false,787,786⟩,⟨242,242,325,0,242,325,567,false,false,740,739⟩,⟨243,327,503,0,243,461,788,false,false,833,832⟩]
theorem gridCheck23 : gridPart23.all GridWitness1155.ok=true := by decide +kernel
end Recovery1155
