import GridWitness1155
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def gridPart24 : List GridWitness1155 := [⟨246,318,478,0,246,442,760,false,false,821,820⟩,⟨249,277,387,0,249,373,650,true,false,446,774⟩,⟨254,314,494,0,254,464,778,false,false,828,827⟩,⟨255,320,534,0,255,502,822,false,false,847,846⟩,⟨256,319,534,0,256,503,822,false,false,847,848⟩,⟨258,285,420,0,258,407,692,true,false,471,791⟩]
theorem gridCheck24 : gridPart24.all GridWitness1155.ok=true := by decide +kernel
end Recovery1155
