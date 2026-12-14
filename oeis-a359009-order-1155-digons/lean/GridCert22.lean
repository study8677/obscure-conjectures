import GridWitness1155
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def gridPart22 : List GridWitness1155 := [⟨234,246,320,0,234,314,560,true,false,396,739⟩,⟨234,339,519,0,234,467,806,true,false,498,841⟩,⟨236,297,399,0,236,369,666,false,false,784,783⟩,⟨239,337,544,0,239,495,832,false,false,852,851⟩,⟨240,244,325,0,240,323,567,false,false,741,740⟩,⟨240,295,403,0,240,376,671,false,false,786,787⟩]
theorem gridCheck22 : gridPart22.all GridWitness1155.ok=true := by decide +kernel
end Recovery1155
