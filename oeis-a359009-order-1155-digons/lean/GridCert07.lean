import GridWitness1155
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def gridPart07 : List GridWitness1155 := [⟨105,471,538,0,105,355,826,false,false,857,856⟩,⟨107,399,338,0,107,192,591,false,false,794,793⟩,⟨109,394,334,0,109,192,586,false,false,791,790⟩,⟨109,466,26,0,109,314,1003,false,false,854,277⟩,⟨110,381,319,0,110,184,565,true,false,316,784⟩,⟨111,288,232,0,111,144,432,false,false,730,729⟩]
theorem gridCheck07 : gridPart07.all GridWitness1155.ok=true := by decide +kernel
end Recovery1155
