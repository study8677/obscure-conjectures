import GridWitness1155
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def gridPart09 : List GridWitness1155 := [⟨120,256,216,0,120,148,404,false,false,714,713⟩,⟨121,456,555,0,121,388,844,false,false,861,860⟩,⟨122,210,185,0,122,141,351,false,false,689,688⟩,⟨122,340,290,0,122,181,521,false,false,762,761⟩,⟨124,266,227,0,124,156,422,false,false,720,719⟩,⟨126,396,367,0,126,232,628,false,false,800,799⟩]
theorem gridCheck09 : gridPart09.all GridWitness1155.ok=true := by decide +kernel
end Recovery1155
