import CanonicalLabels

namespace EquilateralChord.TriangleRealization
open Lean.Grind Std A401089 LiteralGeometry CanonicalLabels ComplexPair SupportFourier SupportGeometry UnlabelledChords
open EvenChordGeometry EquilateralIntersections NormalizeTriangle IndexedCount
attribute [local instance] Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {k : Nat} (F : FinePhase R k)

theorem raw_of_on_chord (s e : Int) (a b : ComplexPair R)
    (E : 0<e ∧ e<6*(k:Int)) (Q : s%2=e%2)
    (ha : F.OnChord s e a) (hb : F.OnChord s e b) :
    F.RawEdge a b := by
  have hk := F.posK
  let M := 6*(k:Int)
  let i := (s-e)/2
  let j := (s+e)/2
  have Ii : s-e=2*i := by dsimp [i]; omega
  have Jj : s+e=2*j := by dsimp [j]; omega
  have Mpos : 0<M := by dsimp [M]; omega
  have r (n : Int) : F.Z (2*n)=F.Z (2*(n%M)) := by
    have D := Int.emod_add_mul_ediv n M
    apply (F.Z_eq_div _ _).mpr
    exact ⟨n/M,by dsimp [M] at *; grind⟩
  have ip : 0≤i%M ∧ i%M<M := ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ Mpos⟩
  have jp : 0≤j%M ∧ j%M<M := ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ Mpos⟩
  have ne : i%M≠j%M := by
    intro eq
    have I := Int.emod_add_mul_ediv i M
    have J := Int.emod_add_mul_ediv j M
    have H : j-i=M*(j/M-i/M) := by grind
    have bd : 0<j-i ∧ j-i<M := by dsimp [M]; omega
    have t : 0<j/M-i/M := by
      have eo : 0<M*(j/M-i/M) := by omega
      by_cases h : 0<j/M-i/M
      · exact h
      · have z := Int.mul_nonpos_of_nonneg_of_nonpos (show 0≤M by omega) (show j/M-i/M≤0 by omega)
        omega
    have ml := Int.mul_le_mul_of_nonneg_left (show 1≤j/M-i/M by omega) (show 0≤M by omega)
    rw [Int.mul_one,←H] at ml
    omega
  unfold FinePhase.OnChord at ha hb
  rw [Ii,Jj,r i,r j] at ha hb
  by_cases h : i%M<j%M
  · exact ⟨_,_,ip.1,h,jp.2,ha,hb⟩
  · exact ⟨_,_,jp.1,by omega,ip.2,onSegment_swap _ _ _ ha,onSegment_swap _ _ _ hb⟩

def Placed (s : Nat) (x y z : Int) (a b c : ComplexPair R) : Prop :=
  F.OnChord s (x+3*k) a ∧ F.OnChord s (x+3*k) b ∧
  F.OnChord ((s:Int)+4*k) (y+3*k) b ∧ F.OnChord ((s:Int)+4*k) (y+3*k) c ∧
  F.OnChord ((s:Int)+8*k) (z+3*k) c ∧ F.OnChord ((s:Int)+8*k) (z+3*k) a

def axis (s : Int) (p : ComplexPair R) : R×R :=
  let q := conj (F.Z s)*p
  (q.re,2*(F.Z (4*(k:Int))).im*q.im)

theorem axis_scaled_distance (s : Int) (a b : ComplexPair R) :
    squaredScaled (axis F s a) (axis F s b)=3*norm (a-b) := by
  obtain ⟨_,_,D,_⟩ := unit_normal_components F.P k F.posK F.zero F.half F.add F.unit F.pos
  let u := conj (F.Z s)
  have nu : norm u=1 := (norm_conj _).trans (F.Z_unit _)
  have h : u*a-u*b=u*(a-b) := by grind
  have N : norm (u*a-u*b)=norm (a-b) := by rw [h,norm_prod,nu,Semiring.one_mul]
  have sx : (u*a-u*b).re=((u*a).re-(u*b).re) := re_sub _ _
  have sy : (u*a-u*b).im=((u*a).im-(u*b).im) := im_sub _ _
  let v := (F.Z (4*(k:Int))).im
  change (2*v)^2=3 at D
  change 3*((u*a).re-(u*b).re)^2+(2*v*(u*a).im-2*v*(u*b).im)^2=3*norm (a-b)
  rw [←N]
  unfold norm OrderedCircle.normSq
  rw [sx,sy]
  have Q : (2*v*(u*a).im-2*v*(u*b).im)^2=(2*v)^2*((u*a).im-(u*b).im)^2 := by grind
  rw [Q,D]
  grind

theorem axis_intersections (s : Nat) (x y z : Int) (a b c : ComplexPair R)
    (P : Placed F s x y z a b c) :
    let X := (F.Z (x+3*k)).re
    let Y := (F.Z (y+3*k)).re
    let Z := (F.Z (z+3*k)).re
    axis F s a=V X Z ∧ axis F s b=W X Y ∧ axis F s c=U Y Z := by
  dsimp only
  let X := (F.Z (x+3*k)).re
  let Y := (F.Z (y+3*k)).re
  let Z := (F.Z (z+3*k)).re
  have T (p : ComplexPair R) := normal_equations F.P k s p X Y Z F.posK F.zero F.half F.add F.unit F.pos
  change axis F s a=V X Z ∧ axis F s b=W X Y ∧ axis F s c=U Y Z
  rcases P with ⟨A,B,C,D,E,H⟩
  refine ⟨(V_exact _ _ _).mpr ⟨(T a).1.mp (F.chord_projection _ _ _ A),
    (T a).2.2.mp (F.chord_projection _ _ _ H)⟩,
    (W_exact _ _ _).mpr ⟨(T b).1.mp (F.chord_projection _ _ _ B),(T b).2.1.mp (F.chord_projection _ _ _ C)⟩,
    (U_exact _ _ _ (by
    intro w e
    have two : (2:R)≠0 := by grind
    grind)).mpr
      ⟨(T c).2.1.mp (F.chord_projection _ _ _ D),(T c).2.2.mp (F.chord_projection _ _ _ E)⟩⟩

theorem placed_ne_sum (s : Nat) (x y z : Int) (a b c : ComplexPair R)
    (P : Placed F s x y z a b c) (ab : a≠b) :
    (F.Z (x+3*k)).re+(F.Z (y+3*k)).re+(F.Z (z+3*k)).re≠0 := by
  intro h
  obtain ⟨A,B,_⟩ := axis_intersections F s x y z a b c P
  have eq : axis F s a=axis F s b := by rw [A,B]; apply Prod.ext <;> simp only [V,W] <;> grind
  have d := axis_scaled_distance F s a b
  rw [eq] at d
  have D : 3*norm (a-b)=0 := by simp only [squaredScaled] at d; grind
  have three : (3:R)≠0 := by grind
  have Q : norm (a-b)=0 := by grind
  have e := zero_of_norm_zero _ Q
  exact ab (by grind)

theorem placed_literal (s : Nat) (x y z : Int) (a b c : ComplexPair R)
    (P : Placed F s x y z a b c) (Vd : ValidOffsets (k:Int) (x,y,z))
    (par : (s:Int)%2=(x+3*(k:Int))%2)
    (n : (F.Z (x+3*k)).re+(F.Z (y+3*k)).re+(F.Z (z+3*k)).re≠0) :
    F.Literal a b c := by
  have T := axis_intersections F s x y z a b c P
  dsimp only at T
  have N := distinct_of_nonconcurrent _ _ _ (by
    intro w e
    have two : (2:R)≠0 := by grind
    grind) n
  have aB : a≠b := fun e=>N.2.1 (T.1.symm.trans (e ▸ T.2.1))
  have bC : b≠c := fun e=>N.2.2 (T.2.1.symm.trans (e ▸ T.2.2))
  have cA : c≠a := fun e=>N.1 (T.2.2.symm.trans (e ▸ T.1))
  have L := equal_side_lengths (F.Z (x+3*k)).re (F.Z (y+3*k)).re (F.Z (z+3*k)).re
  have e1 := axis_scaled_distance F s b a
  have e2 := axis_scaled_distance F s c a
  have e3 := axis_scaled_distance F s c b
  rw [T.2.1,T.1] at e1
  rw [T.2.2,T.1] at e2
  rw [T.2.2,T.2.1] at e3
  have sym (p q : R×R) : squaredScaled p q=squaredScaled q p := by unfold squaredScaled; grind
  rw [sym] at e1 e3
  rw [L.2.1] at e1
  rw [L.1] at e2
  rw [L.2.2] at e3
  have three : (3:R)≠0 := by grind
  have D := Vd
  simp only [ValidOffsets,SameParity] at D
  exact ⟨aB,bC,cA,by grind,by grind,
    raw_of_on_chord F _ _ _ _ (by omega) par P.1 P.2.1,
    raw_of_on_chord F _ _ _ _ (by omega) (by omega) P.2.2.1 P.2.2.2.1,
    raw_of_on_chord F _ _ _ _ (by omega) (by omega) P.2.2.2.2.1 P.2.2.2.2.2⟩

end EquilateralChord.TriangleRealization
