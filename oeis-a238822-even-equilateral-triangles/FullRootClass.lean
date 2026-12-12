import TripleBlocks

namespace EquilateralChord.FullRootClass
open Lean.Grind A401089
open PrimitivePolynomial PolynomialFrobenius RootCharacterSum CRTCharacter GramTensor GenericGram TreeReduction FixedRootTables
open ShiftedPhases ShiftedBlocks TripleBlocks UniformBlock BlockDecomposition ScaleAdmissible ScaledRootLink
attribute [local instance] Semiring.natCast Ring.intCast
variable {A : Type} [CommRing A]

theorem phase_shift_iff (w : A) (k : Nat) (hk : 0<k) (root : IsExactRoot w (12*k))
    (hInt : ∀ c : Int,c≠0→(c:A)≠0) (dom : ∀ x y : A,x*y=0→x=0∨y=0)
    (L : List Nat) :
    sumR (L.map (rotate k)) (fun j=>w^j)=0 ↔ sumR L (fun j=>w^j)=0 := by
  have f : (fun j=>w^rotate k j)=(fun j=>w^(3*k)*w^j) := by
    funext j
    rw [rotate,←root_exponent w _ _ root.1,Semiring.pow_add]
    grind
  rw [sumR_map,f,sum_factor_left]
  have one : (1:A)≠0 := by have e := hInt 1 (by decide); grind
  have nz := root_pow_nonzero w (12*k) (3*k) (by omega) root one dom
  constructor
  · intro zz; exact (dom _ _ zz).resolve_left nz
  · intro zz; rw [zz,Semiring.mul_zero]

theorem list_two {α : Type} (L : List α) (h : L.length=2) :
    ∃ a b, L=[a,b] := by
  cases L with
  | nil => simp at h
  | cons a l =>
    cases l with
    | nil => simp at h
    | cons b l =>
      have t : l=[] := List.length_eq_zero_iff.mp (by change l.length+1+1=2 at h; omega)
      exact ⟨a,b,by rw [t]⟩

theorem list_three {α : Type} (L : List α) (h : L.length=3) :
    ∃ a b c, L=[a,b,c] := by
  cases L with
  | nil => simp at h
  | cons a l =>
    obtain ⟨b,c,rfl⟩ := list_two l (by simp at h; omega)
    exact ⟨a,b,c,rfl⟩

theorem shifted_classification_forward (w : A) (k : Nat) (hk : 0<k)
    (root : IsExactRoot w (12*k))
    (hInt : ∀ c : Int,c≠0→(c:A)≠0) (dom : ∀ x y : A,x*y=0→x=0∨y=0)
    (x y z : Int) (valid : ValidOffsets k (x,y,z)) (hxy : x≤y) (hyz : y≤z)
    (zero : sumR (shifted k x y z) (fun j=>w^j)=0) : RawFamilies k x y z := by
  let g := Nat.gcd (2*k) 5
  let q := (2*k)/g
  let d := 6*g
  let L := rawSix q d x y z
  have dEven : d%2=0 := by dsimp [d]; omega
  have dq : q*d=12*k := by
    have E : q*g=2*k := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    change q*(6*g)=12*k
    rw [show q*(6*g)=6*(q*g) by grind,E]
    omega
  have castE : (q:Int)*d=12*(k:Int) := by
    have E := congrArg (fun a : Nat=>(a:Int)) dq
    push_cast at E
    exact E
  have shift : L.map (rotate k)=shifted k x y z := shift_list k q d hk dEven castE x y z valid
  have zz : sumR L (fun i=>w^i)=0 :=
    (phase_shift_iff w k hk root hInt dom L).mp (shift ▸ zero)
  have rrt : IsExactRoot w (6*(2*k)) := by rwa [show 6*(2*k)=12*k by omega]
  rcases even_raw_dichotomy k hk x y z valid hxy hyz w rrt hInt dom zz with h|⟨l,r,P,zl,zr,lt⟩
  · exact h
  · have part : (shifted k x y z).Perm (l.map (rotate k)++r.map (rotate k)) := by
      change L.Perm (l++r) at P
      simpa only [shift,List.map_append] using P.map (rotate k)
    have SL : sumR (l.map (rotate k)) (fun i=>w^i)=0 := rotate_zero w k root _ zl
    have SR : sumR (r.map (rotate k)) (fun i=>w^i)=0 := rotate_zero w k root _ zr
    have two (S : List Nat) (len : S.length=2) (zS : sumR S (fun i=>w^i)=0)
        (mem : ∀ j∈S,j∈shifted k x y z) : RawFamilies k x y z := by
      obtain ⟨a,b,rfl⟩ := list_two S len
      simp only [sumR] at zS
      exact Or.inl (two_block_shifted w k hk root dom x y z valid hxy hyz zero a b
        (mem _ (by simp)) (mem _ (by simp)) (by grind))
    rcases lt with e|e|e
    · exact two _ (by simpa) SL (fun j hj=>part.mem_iff.mpr (List.mem_append_left _ hj))
    · exact two _ (by simpa) SR (fun j hj=>part.mem_iff.mpr (List.mem_append_right _ hj))
    · have len : (l.map (rotate k)).length=3 := by simpa using e.1
      obtain ⟨a,b,c,P3⟩ := list_three _ len
      have mm (j : Nat) (hj : j∈[a,b,c]) : j∈shifted k x y z :=
        part.mem_iff.mpr (List.mem_append_left _ (P3 ▸ hj))
      rw [P3] at SL
      simp only [sumR] at SL
      exact Or.inr (Or.inl (three_block_shifted w k hk root hInt dom x y z valid hxy hyz a b c
        (mm _ (by simp)) (mm _ (by simp)) (mm _ (by simp)) (by grind)))


theorem three_stride_zero (w : A) (k a : Nat) (hk : 0<k)
    (root : IsExactRoot w (12*k)) (dom : ∀ x y : A,x*y=0→x=0∨y=0) :
    w^a+w^(a+4*k)+w^(a+8*k)=0 := by
  have root' : IsExactRoot w ((4*k)*3) := by rwa [show (4*k)*3=12*k by omega]
  have r := root_power_block w (4*k) 3 (by omega) root'
  have n : w^(4*k)≠1 := fun h=>r.2 1 (by decide) (by decide) (by rwa [Semiring.pow_one])
  have eq := geometric_root_zero (w^(4*k)) 3 r.1 n dom
  change (w^(4*k))^0+((w^(4*k))^1+((w^(4*k))^2+0))=0 at eq
  rw [Semiring.pow_zero,Semiring.pow_one,pow_power,
    show 4*k*2=8*k by omega] at eq
  rw [Semiring.pow_add,Semiring.pow_add]
  grind

theorem small_exception_shifted (w : A) (t : Nat) (ht : 0<t)
    (root : IsExactRoot w (12*(5*t)))
    (hInt : ∀ c : Int,c≠0→(c:A)≠0) (dom : ∀ x y : A,x*y=0→x=0∨y=0) :
    (sumR (shifted (5*t) (-9*(t:Int)) (3*(t:Int)) (5*(t:Int))) (fun j=>w^j)=0) ∧
    (sumR (shifted (5*t) (-5*(t:Int)) (-3*(t:Int)) (9*(t:Int))) (fun j=>w^j)=0) := by
  have R : IsExactRoot w ((2*t)*30) := by rwa [show (2*t)*30=12*(5*t) by omega]
  have r := root_power_block w (2*t) 30 (by omega) R
  let L : List Nat := [3,27,9,21,10,20]
  let K : List Nat := [5,25,6,24,12,18]
  have hL := key_sum_correct 30 (Or.inr rfl) (w^(2*t)) r hInt dom L (by decide)
    (by intro j hj; simp [L] at hj; omega)
  have hK := key_sum_correct 30 (Or.inr rfl) (w^(2*t)) r hInt dom K (by decide)
    (by intro j hj; simp [K] at hj; omega)
  have ZL := hL.mp (by decide)
  have ZK := hK.mp (by decide)
  have mapL : L.map ((2*t)*·)=shifted (5*t) (-9*(t:Int)) (3*(t:Int)) (5*(t:Int)) := by
    simp only [L,List.map_cons,List.map_nil,List.cons.injEq,shifted,lo,hi]
    push_cast
    refine ⟨?_,?_,?_,?_,?_,?_,trivial⟩ <;> omega
  have mapK : K.map ((2*t)*·)=shifted (5*t) (-5*(t:Int)) (-3*(t:Int)) (9*(t:Int)) := by
    simp only [K,List.map_cons,List.map_nil,List.cons.injEq,shifted,lo,hi]
    push_cast
    refine ⟨?_,?_,?_,?_,?_,?_,trivial⟩ <;> omega
  constructor
  · rw [←mapL,sumR_map]
    simpa only [pow_power] using ZL
  · rw [←mapK,sumR_map]
    simpa only [pow_power] using ZK

theorem shifted_classification_backward (w : A) (k : Nat) (hk : 0<k)
    (root : IsExactRoot w (12*k)) (hInt : ∀ c : Int,c≠0→(c:A)≠0)
    (dom : ∀ x y : A,x*y=0→x=0∨y=0)
    (x y z : Int) (valid : ValidOffsets k (x,y,z))
    (fam : RawFamilies k x y z) : sumR (shifted k x y z) (fun j=>w^j)=0 := by
  simp only [ValidOffsets] at valid
  rcases fam with h|h|⟨hK,h⟩
  · have Z := (coord_zero_iff w k y hk root dom (by omega)).mpr h.1
    have E := (coord_pair_zero_iff w k x z hk root dom (by omega) (by omega)).mpr h.2
    exact (shifted_zero_coords w k x y z).mpr (by grind)
  · have A : lo k z=lo k x+4*k := by simp only [lo]; omega
    have B : hi k y=lo k x+8*k := by simp only [lo,hi]; omega
    have C : hi k x=lo k y+8*k := by simp only [lo,hi]; omega
    have D : hi k z=lo k y+4*k := by simp only [lo,hi]; omega
    have P := three_stride_zero w k (lo k x) hk root dom
    have Q := three_stride_zero w k (lo k y) hk root dom
    simp only [shifted,sumR,A,B,C,D]
    grind
  · let t := k/5
    have kt : k=5*t := by dsimp [t]; omega
    have tpos : 0<t := by omega
    have T : (k:Int)/5=(t:Int) := by dsimp [t]
    have r : IsExactRoot w (12*(5*t)) := kt ▸ root
    have E := small_exception_shifted w t tpos r hInt dom
    rw [T] at h
    rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · rw [kt]; exact E.1
    · rw [kt]; exact E.2

theorem shifted_root_classification (w : A) (k : Nat) (hk : 0<k)
    (root : IsExactRoot w (12*k))
    (hInt : ∀ c : Int,c≠0→(c:A)≠0) (dom : ∀ x y : A,x*y=0→x=0∨y=0)
    (x y z : Int) (valid : ValidOffsets k (x,y,z)) (hxy : x≤y) (hyz : y≤z) :
    sumR (shifted k x y z) (fun j=>w^j)=0 ↔ RawFamilies k x y z :=
  ⟨shifted_classification_forward w k hk root hInt dom x y z valid hxy hyz,
    shifted_classification_backward w k hk root hInt dom x y z valid⟩

end EquilateralChord.FullRootClass
