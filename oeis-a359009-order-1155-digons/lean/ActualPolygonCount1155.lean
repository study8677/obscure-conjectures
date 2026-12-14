import PhysicalComplete1155
import ExactFaceList1155

namespace N1155
open A359AllOrder IntCap AwgnCompletion Lean.Grind Lean.Grind.OrderedRing A359Topology Recovery1155
local notation "R" => RatCompletion
set_option maxRecDepth 1000000
set_option maxHeartbeats 8000000

theorem primitive_frame_nonzero1155 (a : Point R) (ua : a.normSq=1)
    (prim : ∀ k,0<k→k<1155→a.cpow k≠Point.one) : (frame a).normSq≠0 := by
  let z : Point R := ⟨0,0⟩
  let u := a.cpow 0
  let v := a.cpow 22
  let p := a.cpow 214
  let q := a.cpow 1153
  let C := u.add v
  have U : u=Point.one := rfl
  have Cnz : C≠z := by
    intro eq
    have A := congrArg Point.x eq
    have B := congrArg Point.y eq
    change u.x+v.x=0 at A
    change u.y+v.y=0 at B
    rw [U] at A B
    have vx : v.x= -1 := by grind [Point.one]
    have vy : v.y=0 := by grind [Point.one]
    have t : a.cpow 44=Point.one := by
      rw [show (44:Nat)=22+22 by decide,turn_pows]
      change turn v v=Point.one
      apply point_ext_rc <;> simp only [turn,Point.cmul,Point.one,vx,vy] <;> grind
    exact prim 44 (by decide) (by decide) t
  have ne : u≠v := by
    intro h
    exact prim 22 (by decide) (by decide) (h.symm.trans U)
  have inj := faithful_of_primitive1155 a ua prim
  have pu : p≠u := fun h=> (by decide : (214:Fin 1155)≠0) (inj h)
  have pv : p≠v := fun h=> (by decide : (214:Fin 1155)≠22) (inj h)
  have centered (w : Point R) (hw : w.normSq=1) : circlePower z 1 w=0 := by
    simp only [circlePower,Point.sub,Point.normSq] at *
    dsimp [z]
    grind
  have paired (w t : Point R) (s : w.add t=C) (ht : t.normSq=1) : circlePower C 1 w=0 := by
    rw [←s]
    simp only [circlePower,Point.sub,Point.add,Point.normSq] at *
    grind
  have eq : C≠p.add q := by
    intro h
    have uu0 := centered u (cpow_unit a ua 0)
    have vv0 := centered v (cpow_unit a ua 22)
    have pp0 := centered p (cpow_unit a ua 214)
    have uu1 := paired u v rfl (cpow_unit a ua 22)
    have vu : v.add u=C := point_ext_rc _ _ (by grind [Point.add]) (by grind [Point.add])
    have vv1 := paired v u vu (cpow_unit a ua 0)
    have pp1 := paired p q h.symm (cpow_unit a ua 1153)
    obtain ⟨r,H⟩ := circle_intersection_at_most_two z C u 1 1 (Or.inl (Ne.symm Cnz)) uu0 uu1
    have rv : v=r := (H v vv0 vv1).resolve_left (Ne.symm ne)
    have rp : p=r := (H p pp0 pp1).resolve_left pu
    exact pv (rp.trans rv.symm)
  have h := point_sub_ne_coord (p.add q) C (Ne.symm eq)
  have vpos := norm_positive_of_nonzero_coord (frame a) h
  grind

theorem exact_physical_digon_list_1155_from_arithmetic (rows : AllShellArithmetic1155) :
    ∃ P : Polygon 1155, ∃ faces : List PlaneSet, faces.length=2310 ∧ faces.Nodup ∧
      ∀ F,PhysicalDigon1155 P F ↔ F∈faces := by
  obtain ⟨a,ua,ha,prim,faces,len,nd,full⟩ := exact_face_list_1155_from_arithmetic rows
  let P : Polygon 1155 := ⟨a,ua,ha,faithful_of_primitive1155 a ua prim⟩
  have d : (frame P.gen).normSq≠0 := primitive_frame_nonzero1155 a ua prim
  exact ⟨P,physical_face_list_from_chart1155 P d faces len nd full⟩

#print axioms exact_physical_digon_list_1155_from_arithmetic
end N1155
