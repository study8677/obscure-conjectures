import ThirdExclusion1155
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def thirdCases1155 : List ThirdWitness1155 := [⟨14,557,419,0,14,148,705,6,35⟩,⟨28,328,187,0,28,37,365,24,1124⟩,⟨77,360,256,0,77,115,475,28,93⟩,⟨196,347,417,0,196,342,689,78,256⟩,⟨244,278,380,0,244,363,641,173,359⟩,⟨269,302,508,0,269,492,794,151,402⟩]
theorem thirdCases1155_pass : thirdCases1155.all (fun W=>decide (W.box.hi<0))=true := by decide +kernel
theorem thirdCases1155_count : thirdCases1155.length=6 := by decide
#print axioms thirdCases1155_pass
end Recovery1155
