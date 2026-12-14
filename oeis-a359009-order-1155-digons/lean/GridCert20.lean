import GridWitness1155
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def gridPart20 : List GridWitness1155 := [⟨211,219,266,0,211,262,481,false,false,712,711⟩,⟨214,351,480,0,214,412,763,false,false,827,826⟩,⟨216,345,466,0,216,402,747,true,false,459,820⟩,⟨217,295,363,0,217,324,619,false,false,770,769⟩,⟨220,348,493,0,220,429,777,false,false,831,830⟩,⟨221,353,526,0,221,460,813,false,false,845,844⟩]
theorem gridCheck20 : gridPart20.all GridWitness1155.ok=true := by decide +kernel
end Recovery1155
