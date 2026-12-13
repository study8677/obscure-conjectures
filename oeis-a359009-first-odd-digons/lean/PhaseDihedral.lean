import GapSymmetry

namespace A359009.PhaseDihedral
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier UnlabelledChords
open PhasePowersReplay A359009.RadicalPower

variable {R : Type} [Field R]

def pt (P : Int→R×R) (j : Int) : ComplexPair R := asPoint (P (2*j))

theorem plus (P : Int→R×R) (A : ∀ i j,P (i+j)=cmul (P i) (P j)) (i j : Int) :
    pt P (i+j)=pt P i*pt P j := by
  unfold pt
  rw [show 2*(i+j)=2*i+2*j by omega,A]
  rfl

theorem full (P : Int→R×R) (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (n : Int) (H : P n=(-1,0)) : pt P n=1 := by
  unfold pt
  rw [show 2*n=n+n by omega,A,H]
  have re1 : (1:ComplexPair R).re=1 := rfl
  have im1 : (1:ComplexPair R).im=0 := rfl
  apply ComplexPair.ext <;> simp only [asPoint,cmul,re1,im1] <;> grind

theorem period (P : Int→R×R) (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (n : Int) (H : P n=(-1,0)) (b k : Int) : pt P (b+n*k)=pt P b := by
  have s (a : Int) : pt P (a+n)=pt P a := by rw [plus P A,full P A n H,Semiring.mul_one]
  have Q (a : Int) (j : Nat) : pt P (a+n*(j:Int))=pt P a := by
    induction j with
    | zero => simp
    | succ j ih =>
      have E : a+n*↑(j+1)=a+n*(j:Int)+n := by
        rw [Int.natCast_add_one]; grind
      rw [E,s,ih]
  by_cases K : 0≤k
  · have E : ((k.toNat):Int)=k := by omega
    simpa only [E] using Q b k.toNat
  · have E : ((-k).toNat:Int)= -k := by omega
    have T := Q (b+n*k) (-k).toNat
    rw [E,show b+n*k+n*(-k)=b by grind] at T
    exact T.symm

theorem reduce (P : Int→R×R) (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (n : Int) (H : P n=(-1,0)) (j : Int) : pt P (j%n)=pt P j := by
  conv => rhs; rw [←Int.emod_add_mul_ediv j n,period P A n H]

theorem unit (P : Int→R×R) (U : ∀ i,normSq (P i).1 (P i).2=1) (j : Int) :
    norm (pt P j)=1 := U (2*j)

theorem neg (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : ∀ i,normSq (P i).1 (P i).2=1) (j : Int) :
    pt P (-j)=conj (pt P j) := by
  have K := plus P A j (-j)
  rw [show j+ -j=0 by omega] at K
  have E : pt P 0=1 := by unfold pt; rw [Int.mul_zero,O]; rfl
  rw [E] at K
  have N : conj (pt P j)*pt P j=1 := by
    rw [CommSemiring.mul_comm,mul_conj,unit P U]
    rfl
  have F := congrArg (fun t : ComplexPair R=>conj (pt P j)*t) K
  rwa [←Semiring.mul_assoc,N,Semiring.one_mul,Semiring.mul_one,eq_comm] at F

theorem residual_rotate (u a b x : ComplexPair R) (U : norm u=1) :
    residual (u*a) (u*b) (u*x)=residual a b x := by
  unfold residual
  have A : u*x-(u*a+u*a)=u*(x-(a+a)) := by grind
  have B : u*x-(u*b+u*b)=u*(x-(b+b)) := by grind
  rw [A,B,dot_rotate u _ _ U]

theorem residual_conj (a b x : ComplexPair R) :
    residual (conj a) (conj b) (conj x)=residual a b x := by
  unfold residual
  simp only [dot_formula,re_sub,im_sub,re_add,im_add,re_conj,im_conj]
  grind

theorem translated_powers (P : Int→R×R) (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : ∀ i,normSq (P i).1 (P i).2=1)
    (n : Int) (H : P n=(-1,0)) (t i j : Int) (x : ComplexPair R) :
    residual (pt P ((i+t)%n)) (pt P ((j+t)%n)) (pt P t*x)=residual (pt P i) (pt P j) x := by
  rw [reduce P A n H,reduce P A n H,show i+t=t+i by omega,show j+t=t+j by omega,plus P A,plus P A]
  exact residual_rotate _ _ _ _ (unit P U t)

theorem reflected_powers (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : ∀ i,normSq (P i).1 (P i).2=1)
    (n : Int) (H : P n=(-1,0)) (t i j : Int) (x : ComplexPair R) :
    residual (pt P ((t-i)%n)) (pt P ((t-j)%n)) (pt P t*conj x)=
      residual (pt P i) (pt P j) x := by
  rw [reduce P A n H,reduce P A n H,show t-i=t+ -i by omega,show t-j=t+ -j by omega,
      plus P A,plus P A,neg P O A U,neg P O A U,residual_rotate _ _ _ _ (unit P U t),residual_conj]

end A359009.PhaseDihedral
