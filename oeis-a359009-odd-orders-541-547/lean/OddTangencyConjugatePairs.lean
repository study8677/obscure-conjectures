import OddRootParityUnits
import OddTangencyGeometryBridge

namespace A359AllOrder
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion
local notation "R" => RatCompletion
local notation "𝟙" => (Point.one : Point R)
local infixl:70 " *ₚ " => turn

theorem Polygon.odd_square_root_vertex {n} (P : Polygon n) (odd : n%2=1) (i : Fin n) :
    ∃ j : Fin n, P.vert j *ₚ P.vert j=P.vert i := by
  by_cases ev : i.val%2=0
  · let j : Fin n := ⟨i.val/2,by have := i.isLt;omega⟩
    refine ⟨j,?_⟩
    rw [←P.shift_vert]
    congr 1
    apply Fin.ext
    change ((i.val/2)+(i.val/2))%n=i.val
    rw [show i.val/2+i.val/2=i.val by omega,Nat.mod_eq_of_lt i.isLt]
  · let j : Fin n := ⟨(i.val+n)/2,by have := i.isLt;omega⟩
    refine ⟨j,?_⟩
    rw [←P.shift_vert]
    congr 1
    apply Fin.ext
    change ((i.val+n)/2+(i.val+n)/2)%n=i.val
    rw [show (i.val+n)/2+(i.val+n)/2=i.val+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]

theorem Polygon.no_positive_quarter_vertex {n} (P : Polygon n) (odd : n%2=1) (i : Fin n) :
    P.vert i≠⟨0,1⟩ := by
  intro h
  let u : Point R := ⟨0,1⟩
  have pow : u.cpow n=𝟙 := by have z:=P.vert_period i; rwa [h] at z
  have h1 : u.cpow 1=u := by
    change 𝟙 *ₚ u=u
    exact turn_identity _
  have h2 : u.cpow 2=⟨-1,0⟩ := by
    change u.cpow 1 *ₚ u=_
    rw [h1];apply point_ext_rc <;> grind [turn,Point.cmul]
  have h3 : u.cpow 3=⟨0,-1⟩ := by
    change u.cpow 2 *ₚ u=_
    rw [h2];apply point_ext_rc <;> grind [turn,Point.cmul]
  have h4 : u.cpow 4=𝟙 := by
    change u.cpow 3 *ₚ u=_
    rw [h3];apply point_ext_rc <;> grind [turn,Point.cmul,Point.one]
  have multiple (k : Nat) : u.cpow (4*k)=𝟙 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.mul_succ,turn_pows,ih,h4,turn_one_right]
  have t : n=4*(n/4)+1 ∨ n=4*(n/4)+3 := by omega
  rcases t with a|a
  · rw [a,turn_pows,multiple,h1,turn_identity] at pow
    have e := congrArg Point.x pow
    change (0:R)=1 at e
    grind
  · rw [a,turn_pows,multiple,h3,turn_identity] at pow
    have e := congrArg Point.x pow
    change (0:R)=1 at e
    grind

theorem unit_equal_sum_or_swapped (a b : Point R) (ha : a.normSq=1) (hb : b.normSq=1)
    (hs : a.x+a.y=b.x+b.y) : a=b ∨ a.x=b.y ∧ a.y=b.x := by
  have prod : (a.x-b.x)*(a.x-b.y)=0 := by grind [Point.normSq]
  by_cases e : a.x=b.x
  · left
    exact point_ext_rc _ _ e (by grind)
  · right
    have y := zero_factor_right (a.x-b.x) (a.x-b.y) (by grind) prod
    exact ⟨by grind,by grind⟩

theorem Polygon.vertex_equal_sum {n} (P : Polygon n) (odd : n%2=1)
    (i j : Fin n) (h : (P.vert i).x+(P.vert i).y=(P.vert j).x+(P.vert j).y) :
    P.vert i=P.vert j := by
  rcases unit_equal_sum_or_swapped _ _ (P.vert_unit i) (P.vert_unit j) h with e|e
  · exact e
  · have x : P.vert i *ₚ P.vert j=⟨0,1⟩ := by
      have ui := P.vert_unit i
      apply point_ext_rc <;> grind [Point.normSq,turn,Point.cmul]
    rw [←P.shift_vert] at x
    exact False.elim (P.no_positive_quarter_vertex odd _ x)

theorem real_coord_or_conj {p q : Point R} (hp : p.normSq=1) (hq : q.normSq=1)
    (eq : p.x=q.x) : p=q ∨ p=conj q := by
  have prod : (p.y-q.y)*(p.y+q.y)=0 := by grind [Point.normSq]
  by_cases e : p.y=q.y
  · exact Or.inl (point_ext_rc _ _ eq e)
  · have y := zero_factor_right (p.y-q.y) (p.y+q.y) (by grind) prod
    right
    exact point_ext_rc _ _ eq (by grind [conj])

theorem Polygon.conjugate_circle_axis_sum {n} (P : Polygon n) (i : Fin n)
    (z : Point R) (hy : z.y=0) (hs : P.vert i≠conj (P.vert i))
    (on : (diameterCarrier (P.vert i) (conj (P.vert i)) hs).has z) :
    ∃ j : Fin n, (P.vert j=P.vert i∨P.vert j=conj (P.vert i)) ∧
      z.x/2=(P.vert j).x+(P.vert j).y := by
  let a := P.vert i
  have e : (z.x-2*a.x)*(z.x-2*a.x)=4*a.y*a.y := by
    change (z.sub (a.add (conj a))).normSq-(a.sub (conj a)).normSq=0 at on
    grind [Point.normSq,Point.add,Point.sub,conj]
  have m : (z.x-2*a.x-2*a.y)*(z.x-2*a.x+2*a.y)=0 := by grind
  by_cases q : z.x-2*a.x-2*a.y=0
  · exact ⟨i,Or.inl rfl,by change z.x/2=a.x+a.y;grind⟩
  · have v := zero_factor_right (z.x-2*a.x-2*a.y) (z.x-2*a.x+2*a.y) q m
    let j := oddUnshift i ⟨0,Nat.zero_lt_of_lt i.isLt⟩
    have eq : P.vert j=conj a := (P.conj_vert i).symm
    refine ⟨j,Or.inr eq,?_⟩
    rw [eq]
    grind [conj]

theorem opposite_normalized_choice (p q : Point R)
    (a b : Point R) (ha : p=a∨p=conj a) (hb : q=b∨q=conj b) (h : p=q) :
    a=b∨a=conj b := by
  have cc (z : Point R) : conj (conj z)=z := by
    apply point_ext_rc <;> grind [conj]
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact Or.inl h
  · exact Or.inr h
  · right
    have z := congrArg conj h
    rwa [cc] at z
  · left
    have z := congrArg conj h
    rwa [cc,cc] at z

theorem Polygon.conjugate_pair_tangency {n} (P : Polygon n) (odd : n%2=1)
    (i j : Fin n) (hi : P.vert i≠conj (P.vert i)) (hj : P.vert j≠conj (P.vert j))
    (p : Point R)
    (aon : (diameterCarrier (P.vert i) (conj (P.vert i)) hi).has p)
    (bon : (diameterCarrier (P.vert j) (conj (P.vert j)) hj).has p)
    (gap : tangencyGap (diameterCarrier (P.vert i) (conj (P.vert i)) hi)
      (diameterCarrier (P.vert j) (conj (P.vert j)) hj)=0) :
    P.vert i=P.vert j ∨ P.vert i=conj (P.vert j) := by
  let a := P.vert i
  let b := P.vert j
  by_cases x : a.x=b.x
  · exact real_coord_or_conj (P.vert_unit i) (P.vert_unit j) x
  · have dt := (tangency_at_intersection_iff_gap_zero _ _ _ aon bon).mpr gap
    change tangencyDet (p.sub (a.add (conj a))) (p.sub (b.add (conj b)))=0 at dt
    have ey : (a.x-b.x)*p.y=0 := by grind [tangencyDet,Point.sub,Point.add,conj]
    have py := zero_factor_right _ _ (by grind : a.x-b.x≠0) ey
    obtain ⟨k,ka,kx⟩ := P.conjugate_circle_axis_sum i p py hi aon
    obtain ⟨l,lb,lx⟩ := P.conjugate_circle_axis_sum j p py hj bon
    exact opposite_normalized_choice _ _ _ _ ka lb (P.vertex_equal_sum odd k l (kx.symm.trans lx))

#print axioms Polygon.conjugate_pair_tangency
end A359AllOrder
