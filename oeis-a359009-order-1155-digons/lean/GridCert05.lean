import GridWitness1155
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def gridPart05 : List GridWitness1155 := [⟨83,373,114,0,83,342,1124,false,false,772,194⟩,⟨84,407,311,0,84,150,557,false,false,791,790⟩,⟨85,281,86,0,85,269,1143,false,false,723,145⟩,⟨94,406,326,0,94,170,576,false,false,794,793⟩,⟨95,371,288,0,95,150,521,true,false,291,774⟩,⟨97,277,212,0,97,122,399,false,false,722,721⟩]
theorem gridCheck05 : gridPart05.all GridWitness1155.ok=true := by decide +kernel
end Recovery1155
