import GridWitness1155
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def gridPart12 : List GridWitness1155 := [⟨139,392,385,0,139,259,651,false,false,803,802⟩,⟨140,429,35,0,140,320,1046,false,false,841,263⟩,⟨141,221,34,0,141,215,1149,false,false,698,121⟩,⟨143,218,206,0,143,169,387,false,false,697,698⟩,⟨146,431,556,0,146,414,845,false,false,860,859⟩,⟨147,250,234,0,147,183,433,false,false,716,715⟩]
theorem gridCheck12 : gridPart12.all GridWitness1155.ok=true := by decide +kernel
end Recovery1155
