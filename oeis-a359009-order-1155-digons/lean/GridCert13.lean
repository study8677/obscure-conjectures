import GridWitness1155
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def gridPart13 : List GridWitness1155 := [⟨147,420,36,0,147,320,1055,false,false,837,260⟩,⟨149,300,55,0,149,280,1135,false,false,746,168⟩,⟨150,351,340,0,150,240,591,false,false,779,778⟩,⟨150,416,479,0,150,346,762,true,false,408,835⟩,⟨152,259,246,0,152,193,452,false,false,722,721⟩,⟨154,301,287,0,154,214,515,false,false,748,747⟩]
theorem gridCheck13 : gridPart13.all GridWitness1155.ok=true := by decide +kernel
end Recovery1155
