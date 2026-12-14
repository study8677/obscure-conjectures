import GridWitness1155
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def gridPart26 : List GridWitness1155 := [⟨273,277,437,0,273,435,712,true,false,492,796⟩,⟨274,276,437,0,274,436,712,false,false,796,795⟩,⟨275,275,437,0,275,437,712,false,false,796,795⟩,⟨277,289,486,0,277,480,769,false,false,821,820⟩,⟨278,288,486,0,278,481,769,false,false,821,820⟩,⟨279,287,486,0,279,482,769,false,false,821,820⟩]
theorem gridCheck26 : gridPart26.all GridWitness1155.ok=true := by decide +kernel
end Recovery1155
