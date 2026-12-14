import GridWitness1155
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def gridPart25 : List GridWitness1155 := [⟨262,290,442,0,262,428,718,false,false,801,800⟩,⟨267,282,434,0,267,427,709,false,false,796,795⟩,⟨269,282,439,0,269,433,715,false,false,798,797⟩,⟨270,301,508,0,270,493,794,false,false,833,832⟩,⟨270,302,514,0,270,498,800,false,false,836,835⟩,⟨271,301,514,0,271,499,800,false,false,836,835⟩]
theorem gridCheck25 : gridPart25.all GridWitness1155.ok=true := by decide +kernel
end Recovery1155
