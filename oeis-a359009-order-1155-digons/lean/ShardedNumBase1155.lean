import FastPhaseSound1155
import NumericRowBase1155

namespace Recovery1155
def numericChunkOK (d start : Nat) (row : List Cut) : Bool :=
  (row.zipIdx start).all (fun ⟨c,i⟩=>fastRootCutOK d (d+i) c)
theorem numericChunk_append1155 (d start : Nat) (xs ys : List Cut) :
    numericChunkOK d start (xs++ys)=
      (numericChunkOK d start xs && numericChunkOK d (start+xs.length) ys) := by
  simp only [numericChunkOK,List.zipIdx_append,List.all_append]
end Recovery1155
