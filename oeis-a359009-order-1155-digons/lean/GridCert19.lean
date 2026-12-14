import GridWitness1155
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def gridPart19 : List GridWitness1155 := [⟨203,253,292,0,203,267,520,false,false,732,731⟩,⟨204,217,257,0,204,251,468,false,false,709,708⟩,⟨206,294,345,0,206,301,595,false,false,763,762⟩,⟨206,371,4,0,206,293,1077,false,false,859,281⟩,⟨208,293,346,0,208,304,597,false,false,763,762⟩,⟨208,345,442,0,208,374,719,false,false,811,810⟩]
theorem gridCheck19 : gridPart19.all GridWitness1155.ok=true := by decide +kernel
end Recovery1155
