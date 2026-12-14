import GridWitness1155
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def gridPart06 : List GridWitness1155 := [⟨97,471,478,0,97,291,762,false,false,844,843⟩,⟨99,474,508,0,99,321,795,false,false,851,850⟩,⟨101,230,57,0,101,223,1148,false,false,698,120⟩,⟨102,417,355,0,102,198,615,false,false,803,802⟩,⟨103,435,88,0,103,357,1077,false,false,816,239⟩,⟨103,474,554,0,103,369,843,false,false,861,860⟩]
theorem gridCheck06 : gridPart06.all GridWitness1155.ok=true := by decide +kernel
end Recovery1155
