import PhasePowersReplay

namespace A359009.CoordinateTape
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open FixedIntervalRecovery FixedPairReplay PhasePowersReplay CheckedPhaseHalfTurn ScaledPhaseBracket
attribute [local instance] Ring.intCast Semiring.natCast

def table (s q : Int) (step : Vec) : Nat→Vec→List Vec
  | 0,_ => []
  | k+1,v => (down q v.1,down q v.2)::table s q step k (vm (s*q) v step)

def initial (s : Int) : Vec := (exactI s 1,exactI s 0)

def vertices (s q : Int) (G : Vec) (n : Nat) : List Vec :=
  table s q (vm (s*q) G G) n (initial (s*q))

theorem table_length (s q : Int) (B : Vec) (n : Nat) (A : Vec) :
    (table s q B n A).length=n := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih => simp [table,ih]

theorem vertices_length (s q : Int) (G : Vec) (n : Nat) :
    (vertices s q G n).length=n := table_length _ _ _ _ _

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem table_sound {s q : Int} (S : 0<s*q) (Q : 0<q)
    {B : Vec} {b : ComplexPair R} (Y : Covers (s*q) B b)
    (n j : Nat) {A V : Vec} {a : ComplexPair R} (X : Covers (s*q) A a)
    (E : (table s q B n A)[j]?=some V) : Covers s V (a*b^j) := by
  induction n generalizing j A a with
  | zero => simp [table] at E
  | succ n ih =>
    cases j with
    | zero =>
      have J : (down q A.1,down q A.2)=V := by simpa [table] using E
      rw [←J,Semiring.pow_zero,Semiring.mul_one]
      exact ⟨down_sound Q X.1,down_sound Q X.2⟩
    | succ j =>
      have K : (table s q B n (vm (s*q) A B))[j]?=some V := by simpa [table] using E
      have W := ih j (vm_sound S X Y) K
      have L : a*b^(j+1)=(a*b)*b^j := by rw [Semiring.pow_succ]; grind
      rwa [L]

theorem vertices_sound {s q : Int} (S : 0<s*q) (Q : 0<q)
    {G V : Vec} {g : ComplexPair R} (T : Covers (s*q) G g)
    (n j : Nat) (E : (vertices s q G n)[j]?=some V) : Covers s V (g^(2*j)) := by
  have O : Covers (s*q) (initial (s*q)) (1:ComplexPair R) := by
    have A := exact_sound (R:=R) (s*q) 1
    have B := exact_sound (R:=R) (s*q) 0
    rw [Ring.intCast_one] at A
    rw [Ring.intCast_zero] at B
    exact ⟨A,B⟩
  have W := table_sound S Q (vm_sound S T T) n j O E
  rw [Semiring.one_mul] at W
  have D : (g*g)^j=g^(2*j) := by
    clear E W
    induction j with
    | zero => simp only [Nat.mul_zero,Semiring.pow_zero]
    | succ j ih =>
      rw [Semiring.pow_succ,ih,show 2*(j+1)=2*j+1+1 by omega,Semiring.pow_succ,Semiring.pow_succ]
      grind
  simpa only [D] using W

theorem phase_vertex_sound {s q : Int} (S : 0<s*q) (Q : 0<q)
    (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    {G V : Vec} (T : Covers (s*q) G (asPoint (P 1)))
    (n j : Nat) (E : (vertices s q G n)[j]?=some V) : Covers s V (asPoint (P (2*(j:Int)))) := by
  have K := vertices_sound S Q T n j E
  rw [←phase_powers P O A (2*j)] at K
  have J : (↑(2*j):Int)=2*(j:Int) := by omega
  rwa [J] at K

theorem half_angle_seed (P : Int→R×R) (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (n : Nat) (N : 2≤n) (U : normSq (P 1).1 (P 1).2=1) (Z : (P (n:Int)).2=0)
    (H : ∀ i : Int,0<i→i<(n:Int)→0<(P i).2)
    (s : Int) (S : 0<s) (C B : Box)
    (Lc : judge s C.lo (n-1)=false) (Uc : judge s C.hi (n-1)=true)
    (Lb : 0≤B.lo) (Ub : 0≤B.hi)
    (L : B.lo*B.lo≤(s*2)*(sub (exactI (s*2) 1) (mul (s*2) C C)).lo)
    (M : (s*2)*(sub (exactI (s*2) 1) (mul (s*2) C C)).hi≤B.hi*B.hi) :
    Covers (s*2) (C,B) (asPoint (P 1)) := by
  have K := actual_bracket P A n N U Z H s C.lo C.hi S Lc Uc
  have X : Holds (s*2) C (P 1).1 := by
    unfold Holds
    rw [Ring.intCast_mul,Ring.intCast_ofNat]
    constructor <;> grind
  have Y := unit_imaginary_enclosure (R:=R) (s:=s*2) (A:=C) (a:=asPoint (P 1))
    (by omega) X U (Std.le_of_lt (H 1 (by omega) (by omega))) B.lo B.hi Lb Ub L M
  exact ⟨X,Y⟩

end A359009.CoordinateTape
