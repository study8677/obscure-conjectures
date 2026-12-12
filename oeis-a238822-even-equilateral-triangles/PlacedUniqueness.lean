import LiteralIndexed

namespace EquilateralChord.PlacedUniqueness
open Lean.Grind Std A401089 LiteralGeometry CanonicalLabels TriangleRealization ComplexPair SupportFourier SupportGeometry UnlabelledChords
open EvenChordGeometry EquilateralIntersections NormalizeTriangle IndexedCount
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {k : Nat} (F : FinePhase R k)

def slot (k s j : Nat) : Int := (s:Int)+4*(k:Int)*(j:Int)

theorem slot_mod (k s j : Nat) (js : j<3) (ss : s<2*k) :
    slot k s j%(6*(k:Int)) = (s:Int)+(if j=0 then 0 else if j=1 then 4*(k:Int) else 2*(k:Int)) := by
  have J : j=0∨j=1∨j=2 := by omega
  rcases J with rfl|rfl|rfl
  · simp only [slot,Int.natCast_zero,Int.mul_zero,Int.add_zero,ite_true]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  · simp only [slot,Int.natCast_one,Int.mul_one,Nat.one_ne_zero,ite_false,ite_true]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  · change ((s:Int)+4*(k:Int)*2)%(6*(k:Int))=(s:Int)+2*k
    have h : (s:Int)+4*(k:Int)*2=(s:Int)+2*k+6*k := by omega
    rw [h,Int.add_emod,Int.emod_self,Int.add_zero,Int.emod_emod,Int.emod_eq_of_lt (by omega) (by omega)]

theorem same_slot (s t j l : Nat) (js : j<3) (ls : l<3) (ss : s<2*k) (tt : t<2*k)
    (h : slot k s j%(6*(k:Int))=slot k t l%(6*(k:Int))) : s=t ∧ j=l := by
  rw [slot_mod k s j js ss,slot_mod k t l ls tt] at h
  split at h <;> split at h <;> (try split at h) <;> (try split at h) <;> omega

theorem shared_edge_normal (s t e f : Int) (a b : ComplexPair R) (ab : a≠b)
    (sa : F.OnChord s e a) (sb : F.OnChord s e b) (ta : F.OnChord t f a) (tb : F.OnChord t f b) :
    s%(6*(k:Int))=t%(6*(k:Int)) := by
  have d : b-a≠0 := fun h=>ab (by grind)
  have E := normals_parallel _ _ _ d (F.Z_unit t) (F.Z_unit s)
    (F.chord_edge t f a b ta tb) (F.chord_edge s e a b sa sb)
  exact (F.Z_eq_up_to_sign _ _).mp E

theorem shared_slot (s t j l : Nat) (e f : Int) (a b : ComplexPair R)
    (js : j<3) (ls : l<3) (ss : s<2*k) (tt : t<2*k) (ab : a≠b)
    (sa : F.OnChord (slot k s j) e a) (sb : F.OnChord (slot k s j) e b)
    (ta : F.OnChord (slot k t l) f a) (tb : F.OnChord (slot k t l) f b) :
    s=t ∧ j=l := same_slot s t j l js ls ss tt (shared_edge_normal F _ _ e f a b ab sa sb ta tb)

theorem same_aligned_offset (s e f : Int) (a : ComplexPair R)
    (E : 0<e ∧ e<6*(k:Int)) (H : 0<f ∧ f<6*(k:Int))
    (ea : F.OnChord s e a) (fa : F.OnChord s f a) : e=f := by
  apply chord_offset_unique F.P (12*(k:Int)) e f F.zero F.half F.add F.unit F.pos
    E.1 H.1 (by omega) (by omega)
  exact (F.chord_projection s e a ea).symm.trans (F.chord_projection s f a fa)

theorem placed_unique_index (s t : Nat) (x y z X Y Z : Int) (a b c A B C : ComplexPair R)
    (ss : s<2*k) (tt : t<2*k) (v : ValidOffsets k (x,y,z)) (v' : ValidOffsets k (X,Y,Z))
    (ab : a≠b) (bc : b≠c) (ca : c≠a)
    (P : Placed F s x y z a b c) (Q : Placed F t X Y Z A B C)
    (perm : (A,B,C)∈cycles a b c) : (s,x,y,z)=(t,X,Y,Z) := by
  simp only [cycles,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at perm
  have sh (j l : Nat) (e f : Int) (a b : ComplexPair R) (j3 : j<3) (l3 : l<3) (ne : a≠b)
      (sa : F.OnChord (slot k s j) e a) (sb : F.OnChord (slot k s j) e b)
      (ta : F.OnChord (slot k t l) f a) (tb : F.OnChord (slot k t l) f b) :=
    shared_slot F s t j l e f a b j3 l3 ss tt ne sa sb ta tb
  have same := same_aligned_offset F
  simp only [ValidOffsets] at v v'
  have Z0 (s' : Nat) : slot k s' 0=(s':Int) := by simp [slot]
  have Z1 (s' : Nat) : slot k s' 1=(s':Int)+4*k := by simp [slot]
  have Z2 (s' : Nat) : slot k s' 2=(s':Int)+8*k := by unfold slot; omega
  rcases perm with ⟨J,K,M⟩|⟨J,K,M⟩|⟨J,K,M⟩|⟨J,K,M⟩|⟨J,K,M⟩|⟨J,K,M⟩ <;> subst A <;> subst B <;> subst C
  · have S := (sh 0 0 (x+3*k) (X+3*k) a b (by decide) (by decide) ab
      (by rw [Z0]; exact P.1) (by rw [Z0]; exact P.2.1) (by rw [Z0]; exact Q.1) (by rw [Z0]; exact Q.2.1)).1
    subst t
    have H := same s (x+3*k) (X+3*k) a (by omega) (by omega) P.1 Q.1
    have G := same (s+4*k) (y+3*k) (Y+3*k) b (by omega) (by omega) P.2.2.1 Q.2.2.1
    have E := same (s+8*k) (z+3*k) (Z+3*k) c (by omega) (by omega) P.2.2.2.2.1 Q.2.2.2.2.1
    simp only [Prod.mk.injEq]
    exact ⟨trivial,by omega,by omega,by omega⟩
  · have E := sh 2 0 (z+3*k) (X+3*k) c a (by decide) (by decide) ca
      (by rw [Z2]; exact P.2.2.2.2.1) (by rw [Z2]; exact P.2.2.2.2.2)
      (by rw [Z0]; exact Q.2.1) (by rw [Z0]; exact Q.1)
    omega
  · have E := sh 2 1 (z+3*k) (Y+3*k) c a (by decide) (by decide) ca
      (by rw [Z2]; exact P.2.2.2.2.1) (by rw [Z2]; exact P.2.2.2.2.2)
      (by rw [Z1]; exact Q.2.2.2.1) (by rw [Z1]; exact Q.2.2.1)
    omega
  · have E := sh 1 0 (y+3*k) (X+3*k) b c (by decide) (by decide) bc
      (by rw [Z1]; exact P.2.2.1) (by rw [Z1]; exact P.2.2.2.1)
      (by rw [Z0]; exact Q.1) (by rw [Z0]; exact Q.2.1)
    omega
  · have E := sh 2 0 (z+3*k) (X+3*k) c a (by decide) (by decide) ca
      (by rw [Z2]; exact P.2.2.2.2.1) (by rw [Z2]; exact P.2.2.2.2.2)
      (by rw [Z0]; exact Q.1) (by rw [Z0]; exact Q.2.1)
    omega
  · have E := sh 1 0 (y+3*k) (X+3*k) b c (by decide) (by decide) bc
      (by rw [Z1]; exact P.2.2.1) (by rw [Z1]; exact P.2.2.2.1)
      (by rw [Z0]; exact Q.2.1) (by rw [Z0]; exact Q.1)
    omega

theorem axis_injective (s : Int) (a b : ComplexPair R) (h : axis F s a=axis F s b) : a=b := by
  have d := axis_scaled_distance F s a b
  rw [h] at d
  have three : (3:R)≠0 := by grind
  have D : norm (a-b)=0 := by simp only [squaredScaled] at d; grind
  have E := zero_of_norm_zero _ D
  grind

theorem placed_unique_points (s : Nat) (x y z : Int) (a b c A B C : ComplexPair R)
    (P : Placed F s x y z a b c) (Q : Placed F s x y z A B C) : (a,b,c)=(A,B,C) := by
  obtain ⟨p1,p2,p3⟩ := axis_intersections F s x y z a b c P
  obtain ⟨q1,q2,q3⟩ := axis_intersections F s x y z A B C Q
  exact Prod.ext (axis_injective F s a A (p1.trans q1.symm))
    (Prod.ext (axis_injective F s b B (p2.trans q2.symm)) (axis_injective F s c C (p3.trans q3.symm)))

end EquilateralChord.PlacedUniqueness
