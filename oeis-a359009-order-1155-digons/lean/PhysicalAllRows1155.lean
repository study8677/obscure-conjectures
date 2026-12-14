import ActualPolygonCount1155
import ExactCountAllRows1155

namespace N1155
open A359AllOrder A359Topology Recovery1155

theorem exactly_2310_physical_digons_1155 :
    ∃ P : Polygon 1155, ∃ faces : List PlaneSet, faces.length=2310 ∧ faces.Nodup ∧
      ∀ F, PhysicalDigon1155 P F ↔ F∈faces :=
  exact_physical_digon_list_1155_from_arithmetic allArithmeticCutsChecked1155

#print axioms exactly_2310_physical_digons_1155
end N1155
