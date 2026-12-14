import GridWitness1155
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def gridPart17 : List GridWitness1155 := [⟨187,390,557,0,187,456,846,false,false,859,858⟩,⟨188,271,294,0,188,253,524,false,false,739,738⟩,⟨188,326,364,0,188,295,621,false,false,779,778⟩,⟨188,389,557,0,188,457,846,false,false,859,858⟩,⟨189,280,305,0,189,260,540,false,false,746,745⟩,⟨190,309,342,0,190,283,592,false,false,767,766⟩]
theorem gridCheck17 : gridPart17.all GridWitness1155.ok=true := by decide +kernel
end Recovery1155
