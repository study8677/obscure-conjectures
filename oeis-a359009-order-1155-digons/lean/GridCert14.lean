import GridWitness1155
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def gridPart14 : List GridWitness1155 := [⟨160,417,7,0,160,296,1034,false,false,860,282⟩,⟨164,331,334,0,164,251,582,false,false,771,770⟩,⟨164,337,342,0,164,256,593,false,false,775,774⟩,⟨166,248,250,0,166,209,457,true,false,307,719⟩,⟨166,376,412,0,166,307,683,false,false,807,806⟩,⟨168,256,259,0,168,215,471,false,false,724,723⟩]
theorem gridCheck14 : gridPart14.all GridWitness1155.ok=true := by decide +kernel
end Recovery1155
