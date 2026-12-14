import GridWitness1155
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def gridPart15 : List GridWitness1155 := [⟨168,372,408,0,168,306,678,false,false,805,804⟩,⟨169,403,22,0,169,308,1060,false,false,844,266⟩,⟨179,246,260,0,179,227,473,true,false,322,721⟩,⟨181,195,219,0,181,212,407,false,false,690,689⟩,⟨181,358,407,0,181,319,677,false,false,801,800⟩,⟨181,390,505,0,181,401,791,false,false,841,840⟩]
theorem gridCheck15 : gridPart15.all GridWitness1155.ok=true := by decide +kernel
end Recovery1155
