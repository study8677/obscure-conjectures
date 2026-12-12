import CountConcurrent
import SupportGeometry
import CirclePolynomials

namespace EquilateralChord.EvenChordGeometry
open Lean.Grind Std A401089 ComplexPair SupportGeometry SupportFourier OrderedRing Field.IsOrdered
attribute [local instance] Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem even_chords_meet (P : Int → R × R) (k s x y : Int)
    (h0 : P 0=(1,0)) (hN : P (12*k)=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1)
    (hs : ∀ j, 0<j → j<12*k → 0<(P j).2)
    (hk : 0<k) (hx : -3*k<x ∧ x<3*k) (hy : -3*k<y ∧ y<3*k) :
    let e := x+3*k
    let f := y+3*k
    meets (circleZ P (s-e)) (circleZ P (s+e)) (circleZ P (s+4*k-f)) (circleZ P (s+4*k+f)) ↔
      -2*k≤x+y ∧ x+y≤2*k ∧ -4*k≤x-y ∧ x-y≤4*k := by
  dsimp only
  have h := cyclic_chords_meet P (12*k) s (4*k) (x+3*k) (y+3*k) h0 hN ha hu hs
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  dsimp only at h
  unfold circleZ
  rw [h]
  omega

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem circleZ_period (P : Int → R × R) (k s : Int)
    (_h0 : P 0=(1,0)) (hN : P (12*k)=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b)) :
    circleZ P (s+12*k)=circleZ P s := by
  rw [circleZ_add P ha]
  have e : circleZ P (12*k)=1 := by
    unfold circleZ
    rw [ha,hN]
    change ofPair _ = real (1:R)
    apply ComplexPair.ext <;> simp only [ofPair,re_real,im_real,OrderedCircle.cmul] <;> grind
  rw [e,Semiring.mul_one]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem circleZ_pow (P : Int → R × R) (s : Int)
    (h0 : P 0=(1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (i : Nat) : (circleZ P s)^i=circleZ P (s*(i:Int)) := by
  induction i with
  | zero => have z : circleZ P 0=(1:ComplexPair R) := by unfold circleZ; simp [h0]; rfl
            simpa [Semiring.pow_zero] using z.symm
  | succ i ih =>
    rw [Semiring.pow_succ,ih,Int.natCast_succ,show s*((i:Int)+1)=s*(i:Int)+s by grind,circleZ_add P ha]

theorem circle_root (P : Int → R × R) (k : Nat) (_hk : 0<k)
    (h0 : P 0=(1,0)) (hN : P (12*(k:Int))=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hs : ∀ j, 0<j → j<12*(k:Int) → 0<(P j).2) :
    A401089.RootCharacterSum.IsExactRoot (circleZ P 1) (12*k) := by
  constructor
  · rw [circleZ_pow P 1 h0 ha,Int.one_mul]
    push_cast
    rw [show 12*(k:Int)=0+12*(k:Int) by omega,circleZ_period P k 0 h0 hN ha]
    unfold circleZ
    simp [h0]
    rfl
  · intro j hj hjk e
    rw [circleZ_pow P 1 h0 ha,Int.one_mul] at e
    have ei := congrArg ComplexPair.im e
    change (P ((j:Int)+(j:Int))).2=0 at ei
    by_cases h : (j:Int)+(j:Int)<12*(k:Int)
    · have h' := hs ((j:Int)+(j:Int)) (by omega) h
      grind
    · by_cases eq : (j:Int)+(j:Int)=12*(k:Int)
      · have er := congrArg ComplexPair.re e
        change (P ((j:Int)+(j:Int))).1=1 at er
        rw [eq,hN] at er
        grind
      · have ex : (j:Int)+(j:Int)=12*(k:Int)+((j:Int)+(j:Int)-12*(k:Int)) := by omega
        rw [ex,ha,hN] at ei
        have H := hs ((j:Int)+(j:Int)-12*(k:Int)) (by omega) (by omega)
        simp only [OrderedCircle.cmul] at ei
        grind


def chordEnds (P : Int → R × R) (k s a : Int) : ComplexPair R × ComplexPair R :=
  (circleZ P (s-(a+3*k)),circleZ P (s+(a+3*k)))

def chordMeets (P : Int → R × R) (k s a t b : Int) : Prop :=
  meets (chordEnds P k s a).1 (chordEnds P k s a).2
    (chordEnds P k t b).1 (chordEnds P k t b).2

theorem geometric_eligible (P : Int → R × R) (k s : Int) (p : Triple)
    (h0 : P 0=(1,0)) (hN : P (12*k)=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1)
    (hs : ∀ j, 0<j → j<12*k → 0<(P j).2)
    (hk : 0<k)
    (hx : -3*k<p.1 ∧ p.1<3*k)
    (hy : -3*k<p.2.1 ∧ p.2.1<3*k)
    (hz : -3*k<p.2.2 ∧ p.2.2<3*k) :
    ValidOffsets k p ↔ SameParity p ∧
      chordMeets P k s p.1 (s+4*k) p.2.1 ∧
      chordMeets P k (s+4*k) p.2.1 (s+8*k) p.2.2 ∧
      chordMeets P k (s+8*k) p.2.2 s p.1 := by
  rcases p with ⟨x,y,z⟩
  change -3*k<y ∧ y<3*k at hy
  change -3*k<z ∧ z<3*k at hz
  simp only [chordMeets,chordEnds]
  have A := even_chords_meet P k s x y h0 hN ha hu hs hk hx hy
  have B := even_chords_meet P k (s+4*k) y z h0 hN ha hu hs hk hy hz
  have C := even_chords_meet P k (s+8*k) z x h0 hN ha hu hs hk hz hx
  dsimp only at A B C
  rw [show s+4*k+4*k=s+8*k by omega] at B
  rw [show s+8*k+4*k-(x+3*k)=(s-(x+3*k))+12*k by omega,
    show s+8*k+4*k+(x+3*k)=(s+(x+3*k))+12*k by omega,
    circleZ_period P k _ h0 hN ha,circleZ_period P k _ h0 hN ha] at C
  rw [A,B,C]
  simp only [ValidOffsets,SameParity]
  omega

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem coord_eq_twice_support (P : Int → R × R) (k : Nat) (a : Int)
    (h0 : P 0=(1,0)) (hN : P (12*(k:Int))=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1)
    (hh : -3*(k:Int)<a ∧ a<3*(k:Int)) :
    ShiftedPhases.coord (circleZ P 1) k a =
       real (2*(circleZ P (a+3*k)).re) := by
  unfold ShiftedPhases.coord
  rw [circleZ_pow P 1 h0 ha,circleZ_pow P 1 h0 ha,Int.one_mul,Int.one_mul]
  have H := ShiftedPhases.phase_bounds k a hh
  have e : (ShiftedPhases.lo k a:Int)=a+3*(k:Int) := by simp only [ShiftedPhases.lo]; omega
  have f : (ShiftedPhases.hi k a:Int)= -(a+3*(k:Int))+12*(k:Int) := by
    simp only [ShiftedPhases.hi]
    omega
  rw [e,f,circleZ_period P k _ h0 hN ha,←circleZ_conj P h0 ha hu]
  apply ComplexPair.ext <;> simp only [re_add,im_add,re_conj,im_conj,re_real,im_real] <;> grind

theorem root_support_iff (P : Int → R × R) (k : Nat) (x y z : Int)
    (h0 : P 0=(1,0)) (hN : P (12*(k:Int))=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1)
    (hh : ValidOffsets k (x,y,z)) :
    CountConcurrent.Concurrent (circleZ P 1) k (x,y,z) ↔
    (circleZ P (x+3*k)).re+(circleZ P (y+3*k)).re+(circleZ P (z+3*k)).re=0 := by
  simp only [ValidOffsets] at hh
  simp only [CountConcurrent.Concurrent,ShiftedBlocks.shifted_zero_coords]
  rw [coord_eq_twice_support P k x h0 hN ha hu (by omega),
    coord_eq_twice_support P k y h0 hN ha hu (by omega),
    coord_eq_twice_support P k z h0 hN ha hu (by omega)]
  constructor
  · intro zz
    have e := congrArg ComplexPair.re zz
    simp only [re_add,re_real] at e
    change _ = (0:R) at e
    have two : (2:R)≠0 := by grind
    have h : 2*((circleZ P (x+3*k)).re+(circleZ P (y+3*k)).re+(circleZ P (z+3*k)).re)=0 := by grind
    grind
  · intro zz
    apply ComplexPair.ext
    · simp only [re_add,re_real]
      change _ = (0:R)
      grind
    · simp only [im_add,im_real]
      change _ = (0:R)
      grind


omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem dot_add_right (a b c : ComplexPair R) : dot a (b+c)=dot a b+dot a c := by
  unfold dot
  rw [conj_add,Semiring.left_distrib,re_add]

theorem normal_third (P : Int → R × R) (k s : Nat) (hk : 0<k)
    (h0 : P 0=(1,0)) (hN : P (12*(k:Int))=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hs : ∀ j, 0<j → j<12*(k:Int) → 0<(P j).2) :
    circleZ P (s:Int)+circleZ P ((s:Int)+4*k)+circleZ P ((s:Int)+8*k)=0 := by
  let T := circleZ P 1
  have root := circle_root P k hk h0 hN ha hs
  have E := FullRootClass.three_stride_zero T k s hk root ComplexPair.no_zero_divisors
  simpa [T,circleZ_pow P 1 h0 ha,Int.one_mul,Int.natCast_add,Int.natCast_mul] using E

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem dot_character (P : Int → R × R) (u v : Int) (h0 : P 0=(1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1) :
    dot (circleZ P u) (circleZ P v)=(circleZ P (u-v)).re := by
  unfold dot
  rw [circleZ_conj P h0 ha hu,←circleZ_add P ha,show u+ -v=u-v by omega]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem dot_solve_two (u v : ComplexPair R) (a b : R) (non : u.re*v.im-u.im*v.re≠0) :
    ∃ x : ComplexPair R,dot x u=a ∧ dot x v=b := by
  let D := u.re*v.im-u.im*v.re
  refine ⟨⟨(a*v.im-b*u.im)/D,(u.re*b-v.re*a)/D⟩,?_,?_⟩
  · unfold dot
    simp only [re_mul,re_conj,im_conj,Field.div_eq_mul_inv]
    have z : D*D⁻¹=1 := Field.mul_inv_cancel non
    change (a*v.im-b*u.im)*D⁻¹*u.re-((u.re*b-v.re*a)*D⁻¹*(-u.im))=a
    have calcE : (a*v.im-b*u.im)*D⁻¹*u.re-((u.re*b-v.re*a)*D⁻¹*(-u.im))=a*(D*D⁻¹) := by dsimp [D]; grind
    rw [calcE,z,Semiring.mul_one]
  · unfold dot
    simp only [re_mul,re_conj,im_conj,Field.div_eq_mul_inv]
    have z : D*D⁻¹=1 := Field.mul_inv_cancel non
    change (a*v.im-b*u.im)*D⁻¹*v.re-((u.re*b-v.re*a)*D⁻¹*(-v.im))=b
    have calcE : (a*v.im-b*u.im)*D⁻¹*v.re-((u.re*b-v.re*a)*D⁻¹*(-v.im))=b*(D*D⁻¹) := by dsimp [D]; grind
    rw [calcE,z,Semiring.mul_one]

theorem geometric_concurrent (P : Int → R × R) (k s : Nat) (x y z : Int) (hk : 0<k)
    (h0 : P 0=(1,0)) (hN : P (12*(k:Int))=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1)
    (hs : ∀ j, 0<j → j<12*(k:Int) → 0<(P j).2)
    (hh : ValidOffsets k (x,y,z)) :
    CountConcurrent.Concurrent (circleZ P 1) k (x,y,z) ↔
      ∃ p : ComplexPair R,
        dot p (circleZ P s)=(circleZ P (x+3*k)).re ∧
        dot p (circleZ P ((s:Int)+4*k))=(circleZ P (y+3*k)).re ∧
        dot p (circleZ P ((s:Int)+8*k))=(circleZ P (z+3*k)).re := by
  let u := circleZ P (s:Int)
  let v := circleZ P ((s:Int)+4*k)
  let w := circleZ P ((s:Int)+8*k)
  let a := (circleZ P (x+3*k)).re
  let b := (circleZ P (y+3*k)).re
  let c := (circleZ P (z+3*k)).re
  rw [root_support_iff P k x y z h0 hN ha hu hh]
  change a+b+c=0 ↔ ∃ p : ComplexPair R, dot p u=a ∧ dot p v=b ∧ dot p w=c
  have H : u+v+w=0 := normal_third P k s hk h0 hN ha hs
  have relation (p : ComplexPair R) : dot p u+dot p v+dot p w=0 := by
    rw [←dot_add_right,←dot_add_right,H]
    unfold dot
    simp only [re_mul,re_conj,im_conj]
    change p.re*0-p.im*(-0)=0
    grind
  have nv : u.re*v.im-u.im*v.re≠0 := by
    have C : v*conj u=circleZ P (4*k) := by
      dsimp [u,v]
      rw [circleZ_conj P h0 ha hu,←circleZ_add P ha,show (s:Int)+4*k+ -(s:Int)=4*k by omega]
    have I := congrArg ComplexPair.im C
    simp only [im_mul,re_conj,im_conj] at I
    have E : 0<(circleZ P (4*k)).im := by
      unfold circleZ
      change 0<(P (4*(k:Int)+4*(k:Int))).2
      exact hs _ (by omega) (by omega)
    grind
  constructor
  · intro h
    obtain ⟨p,U,V⟩ := dot_solve_two u v a b nv
    have e := relation p
    exact ⟨p,U,V,by grind⟩
  · rintro ⟨p,U,V,W⟩
    have e := relation p
    rwa [U,V,W] at e

end EquilateralChord.EvenChordGeometry
