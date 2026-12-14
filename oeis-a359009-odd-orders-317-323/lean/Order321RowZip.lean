import Order321FastBox

namespace GeneralOddShell.Order321
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem rowZip_to_range (row : Array Cut) (d m : Nat) (f : Nat→Cut→Bool)
    (hsize : row.size=m)
    (h : (row.toList.zipIdx d).all (fun v=>f v.2 v.1)=true) :
    (List.range' d m).all (fun e=>f e row[e-d]!)=true := by
  apply List.all_eq_true.mpr
  intro e he
  obtain ⟨i,hi,rfl⟩ := List.mem_range'.mp he
  have H : i < (row.toList.zipIdx d).length := by simpa [hsize] using hi
  have Z := List.all_eq_true.mp h _ (List.getElem_mem H)
  rw [List.getElem_zipIdx,Array.getElem_toList] at Z
  have q : i<row.size := hsize.symm ▸ hi
  simpa only [Nat.one_mul,Nat.add_sub_cancel_left,getElem!_pos row i q] using Z

end GeneralOddShell.Order321
