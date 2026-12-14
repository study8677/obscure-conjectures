import GridWitness1155
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def gridPart11 : List GridWitness1155 := [⟨134,351,317,0,134,209,560,false,false,773,772⟩,⟨135,387,369,0,135,243,630,true,false,355,797⟩,⟨136,344,312,0,136,208,552,false,false,769,768⟩,⟨136,430,477,0,136,330,760,false,false,837,836⟩,⟨138,392,67,0,138,332,1095,false,false,803,225⟩,⟨139,327,297,0,139,203,530,false,false,759,758⟩]
theorem gridCheck11 : gridPart11.all GridWitness1155.ok=true := by decide +kernel
end Recovery1155
