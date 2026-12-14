import OddDualAnchorGrid
namespace A359AllOrder
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion
local notation "R" => RatCompletion
local infixl:70 " *ₚ " => turn
local infixl:65 " +ₚ " => Point.add
local infixl:65 " -ₚ " => Point.sub

theorem dualPhaseTurnComm1155 (p q : Point R) : turn p q=turn q p := by
  apply point_ext_rc <;> simp only [turn,Point.cmul] <;> grind only

theorem diameterGridFoot_radial (a b e : Point R) (au : a.normSq=1) (bu : b.normSq=1) :
    diameterGridFoot a b e=(a +ₚ b) +ₚ ((a -ₚ b) *ₚ (e *ₚ conj a)) := by
  apply point_ext_rc
  · have ea := congrArg (fun t : R => e.x*t) au
    have eb := congrArg (fun t : R => e.x*t) bu
    grind only [diameterGridFoot,turn,Point.cmul,Point.add,Point.sub,conj,Point.normSq]
  · have ea := congrArg (fun t : R => e.y*t) au
    have eb := congrArg (fun t : R => e.y*t) bu
    grind only [diameterGridFoot,turn,Point.cmul,Point.add,Point.sub,conj,Point.normSq]

theorem Polygon.gridFoot_radial {n : Nat} (P : Polygon n) (a b j : Fin n) :
    P.gridFoot a b (shifted a j)=(P.vert a +ₚ P.vert b) +ₚ ((P.vert a -ₚ P.vert b) *ₚ P.vert j) := by
  unfold Polygon.gridFoot
  rw [diameterGridFoot_radial _ _ _ (P.vert_unit a) (P.vert_unit b),P.shift_vert]
  have x : (P.vert a *ₚ P.vert j) *ₚ conj (P.vert a)=P.vert j := by
    rw [dualPhaseTurnComm1155 (P.vert a) (P.vert j),←turn_assoc,dualPhaseTurnComm1155 (P.vert a) (conj _),
      turn_conj_unit _ (P.vert_unit a),turn_one_right]
  rw [x]

theorem Polygon.gridFoot_radial_swap {n : Nat} (P : Polygon n) (a b j : Fin n) :
    P.gridFoot b a (shifted b j)=(P.vert a +ₚ P.vert b) -ₚ ((P.vert a -ₚ P.vert b) *ₚ P.vert j) := by
  rw [P.gridFoot_radial]
  apply point_ext_rc <;> grind only [Point.add,Point.sub,turn,Point.cmul]

def doublePhaseShift {n : Nat} (k : Fin (2*n)) : Fin n :=
  ⟨((k.val+n)%(2*n))/2,by
    have hn : 0<2*n := Nat.zero_lt_of_lt k.isLt
    have h := Nat.mod_lt (k.val+n) hn
    omega⟩

noncomputable def Polygon.dualPhasePoint {n : Nat} (P : Polygon n) (a b : Fin n) (k : Fin (2*n)) : Point R :=
  if k.val%2=0 then
    (P.vert a +ₚ P.vert b) +ₚ ((P.vert a -ₚ P.vert b) *ₚ P.vert ⟨k.val/2,by have := k.isLt; omega⟩)
  else
    (P.vert a +ₚ P.vert b) -ₚ ((P.vert a -ₚ P.vert b) *ₚ P.vert (doublePhaseShift k))

def finChordDiff {n} (a b : Fin n) : Fin n :=
  ⟨(a.val+n-b.val)%n,Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩

theorem shifted_finChordDiff {n} (a b : Fin n) : shifted b (finChordDiff a b)=a := by
  apply Fin.ext
  change (b.val+(a.val+n-b.val)%n)%n=a.val
  have en : b.val+(a.val+n-b.val)=a.val+n := by have := b.isLt;omega
  have z := Nat.add_mod b.val (a.val+n-b.val) n
  have w := Nat.add_mod b.val ((a.val+n-b.val)%n) n
  rw [Nat.mod_mod] at w
  rw [w,←z,en,Nat.add_mod_right,Nat.mod_eq_of_lt a.isLt]


def Polygon.dualPhaseOmissions {n : Nat} (_ : Polygon n) (a b : Fin n) : Nat×Nat :=
  (2*(finChordDiff b a).val,(n+2*(finChordDiff a b).val)%(2*n))

theorem doublePhaseShift_recover {n : Nat} (k : Fin (2*n)) (odd : n%2=1) (ko : k.val%2≠0) :
    (n+2*(doublePhaseShift k).val)%(2*n)=k.val := by
  have kodd : k.val%2=1 := by omega
  have even : ((k.val+n)%(2*n))%2=0 := by
    rw [Nat.mod_mul_right_mod]
    omega
  have eq : 2*((k.val+n)%(2*n)/2)=(k.val+n)%(2*n) := by omega
  change (n+2*((k.val+n)%(2*n)/2))%(2*n)=k.val
  rw [eq,Nat.add_mod_mod,show n+(k.val+n)=k.val+2*n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt k.isLt]

theorem Polygon.dualPhasePoint_mem {n : Nat} (P : Polygon n) (odd : n%2=1)
    (a b : Fin n) (k : Fin (2*n)) (h0 : k.val≠(P.dualPhaseOmissions a b).1)
    (h1 : k.val≠(P.dualPhaseOmissions a b).2) :
    P.dualPhasePoint a b k∈P.dualGridVertices a b := by
  unfold Polygon.dualPhasePoint
  by_cases parity : k.val%2=0
  · rw [ite_eq_left parity]
    let j : Fin n := ⟨k.val/2,by have := k.isLt;omega⟩
    change (P.vert a +ₚ P.vert b) +ₚ ((P.vert a -ₚ P.vert b) *ₚ P.vert j)∈_
    rw [←P.gridFoot_radial]
    have nj : shifted a j≠b := by
      intro eq
      apply h0
      have v := P.shift_injective a (eq.trans (shifted_finChordDiff b a).symm)
      change k.val=2*(finChordDiff b a).val
      rw [←v]
      change k.val=2*(k.val/2)
      omega
    apply List.mem_append.mpr
    exact Or.inl (List.mem_map.mpr ⟨_,(List.mem_erase_of_ne nj).mpr (List.mem_finRange _),rfl⟩)
  · rw [ite_eq_right parity,←P.gridFoot_radial_swap]
    have nj : shifted b (doublePhaseShift k)≠a := by
      intro eq
      apply h1
      have v := P.shift_injective b (eq.trans (shifted_finChordDiff a b).symm)
      change k.val=(n+2*(finChordDiff a b).val)%(2*n)
      rw [←v,doublePhaseShift_recover k odd parity]
    apply List.mem_append.mpr
    exact Or.inr (List.mem_map.mpr ⟨_,(List.mem_erase_of_ne nj).mpr (List.mem_finRange _),rfl⟩)

theorem Polygon.dualPhasePoint_vertex {n : Nat} (P : Polygon n) (odd : n%2=1)
    (a b : Fin n) (ab : a≠b) (k : Fin (2*n)) (h0 : k.val≠(P.dualPhaseOmissions a b).1)
    (h1 : k.val≠(P.dualPhaseOmissions a b).2) :
    (P.chord a b ab).has (P.dualPhasePoint a b k) ∧
      ¬regular P.carriers P.marks (P.dualPhasePoint a b k) :=
  P.dualGridVertices_spec a b ab (P.dualPhasePoint_mem odd a b k h0 h1)

#print axioms Polygon.dualPhasePoint_vertex
end A359AllOrder
