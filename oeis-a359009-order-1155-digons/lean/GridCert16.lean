import GridWitness1155
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def gridPart16 : List GridWitness1155 := [⟨184,341,381,0,184,303,644,false,false,789,788⟩,⟨184,372,33,0,184,311,1094,false,false,818,241⟩,⟨185,237,258,0,185,232,469,false,false,716,715⟩,⟨186,243,264,0,186,236,479,false,false,720,719⟩,⟨187,374,464,0,187,371,745,false,false,824,823⟩,⟨187,386,16,0,187,303,1072,false,false,845,267⟩]
theorem gridCheck16 : gridPart16.all GridWitness1155.ok=true := by decide +kernel
end Recovery1155
