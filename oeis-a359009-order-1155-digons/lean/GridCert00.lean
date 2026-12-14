import GridWitness1155
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def gridPart00 : List GridWitness1155 := [⟨1,1,1,0,1,1,2,false,false,578,577⟩,⟨13,564,525,0,13,250,814,false,false,864,863⟩,⟨15,543,356,0,15,92,635,false,false,851,850⟩,⟨19,508,306,0,19,62,570,false,false,833,832⟩,⟨19,528,338,0,19,84,612,false,false,843,842⟩,⟨21,258,115,0,21,255,1152,false,false,707,129⟩]
theorem gridCheck00 : gridPart00.all GridWitness1155.ok=true := by decide +kernel
end Recovery1155
