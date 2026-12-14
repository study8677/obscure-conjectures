import GenericHalfPhaseGeometry
import OddDualGridPhaseLight1155

namespace GeneralOddShell
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology A359AllOrder
local notation "R" => RatCompletion
set_option maxRecDepth 1000000
set_option maxHeartbeats 8000000

theorem halfVal_zero {n : Nat} (P : Polygon n) (odd : n%2=1) : halfVal P 0=Point.one :=
  halfVal_even P odd 0

theorem halfVal_complement {n : Nat} (P : Polygon n) (odd : n%2=1)
    (j : Nat) (jb : j≤2*n) : halfVal P (2*n-j)=conj (halfVal P j) := by
  have T : turn (halfVal P j) (halfVal P (2*n-j))=Point.one := by
    rw [←halfVal_add,show j+(2*n-j)=2*n by omega]
    exact (halfVal_even P odd n).trans P.period
  apply turn_injective _ (halfVal_unit P j)
  rw [T,dualPhaseTurnComm1155 (halfVal P j) (conj _),turn_conj_unit _ (halfVal_unit P j)]

theorem halfVal_dot_cross {n : Nat} (P : Polygon n) (i j : Nat) (ij : i≤j) :
    (halfVal P i).dot (halfVal P j)=(halfVal P (j-i)).x ∧
    (halfVal P i).cross (halfVal P j)=(halfVal P (j-i)).y := by
  have m : i+(j-i)=j := by omega
  have Z := halfVal_add P i (j-i)
  rw [m] at Z
  rw [Z]
  have h := halfVal_unit P i
  simp only [turn,Point.cmul,Point.dot,Point.cross,Point.normSq] at h ⊢
  constructor <;> grind only

theorem halfIx_at_odd_fin {n : Nat} (odd : n%2=1) (j : Fin (2*n)) (jo : j.val%2≠0) :
    halfIx n j.val=(doublePhaseShift j).val := by
  let l := j.val/2
  let u := (n+1)/2
  let r := (j.val+n)%(2*n)
  have J := j.isLt
  have L : j.val=2*l+1 := by dsimp [l];omega
  have R : j.val+n=r ∨ j.val+n=r+2*n := mod_lt_double_cases _ _ (by omega)
  have rN : r/2<n := (doublePhaseShift j).isLt
  have E : u*2=n+1 := by dsimp [u];omega
  have T : u*j.val=n*l+(l+u) := by
    rw [L,Nat.mul_add,←Nat.mul_assoc,E,Nat.add_mul,Nat.one_mul,Nat.mul_one,Nat.add_assoc]
  have H : halfIx n j.val=(l+u)%n := by
    change (u*j.val)%n=(l+u)%n
    rw [T,Nat.mul_add_mod_self_left]
  have Q : l+u=r/2 ∨ l+u=r/2+n := by dsimp [l,u] at *;omega
  change halfIx n j.val=r/2
  rw [H]
  rcases Q with o|o
  · rw [o,Nat.mod_eq_of_lt rN]
  · rw [o,Nat.add_mod_right,Nat.mod_eq_of_lt rN]

theorem actual_dual_grid_phase_generic {n : Nat} (P : Polygon n) (odd : n%2=1)
    (a b : Fin n) (j : Fin (2*n)) :
    P.dualPhasePoint a b j =
      ((P.vert a).add (P.vert b)).add (turn ((P.vert a).sub (P.vert b)) (halfVal P j.val)) := by
  have H := j.isLt
  unfold Polygon.dualPhasePoint
  split
  · rename_i h
    have K : j.val=2*(j.val/2) := by omega
    have E : P.vert ⟨j.val/2,by omega⟩=halfVal P j.val := by
      rw [show halfVal P j.val=halfVal P (2*(j.val/2)) from congrArg (halfVal P) K]
      exact (halfVal_even P odd _).symm
    rw [E]
  · rename_i h
    simp only [halfVal,h,ite_false,halfIx_at_odd_fin odd j h]
    apply point_ext_rc <;> simp only [Polygon.vert,Point.add,Point.sub,turn,Point.cmul] <;> grind only

def puncturedGood (n a b j : Nat) : Bool := (j%n != a%n) && (j%n != b%n)

def reflectedPhase (n base : Nat) (flip : Bool) (j : Nat) :=
  (base+(if flip then 2*n-j else j))%(2*n)

theorem residue_mod_double (a n : Nat) : a%(2*n)%n=a%n :=
  Nat.mod_mul_left_mod a 2 n

theorem punctured_good_base {n : Nat} (nh : 3≤n) (a b : Nat) :
    ∃ k,k≤2∧puncturedGood n a b k=true := by
  have valid (j : Nat) (h : j≤2) (h1 : j≠a%n) (h2 : j≠b%n) :
      puncturedGood n a b j=true := by
    unfold puncturedGood
    rw [Nat.mod_eq_of_lt (by omega : j<n)]
    simp [h1,h2]
  by_cases a0 : a%n=0 <;> by_cases b0 : b%n=0
  · exact ⟨1,by decide,valid 1 (by decide) (by omega) (by omega)⟩
  · by_cases b1 : b%n=1
    · exact ⟨2,by decide,valid 2 (by decide) (by omega) (by omega)⟩
    · exact ⟨1,by decide,valid 1 (by decide) (by omega) (by omega)⟩
  · by_cases a1 : a%n=1
    · exact ⟨2,by decide,valid 2 (by decide) (by omega) (by omega)⟩
    · exact ⟨1,by decide,valid 1 (by decide) (by omega) (by omega)⟩
  · exact ⟨0,by decide,valid 0 (by decide) (by omega) (by omega)⟩

private theorem mod_distinct_short {n a b : Nat} (h : a<b) (short : b-a<n) :
    a%n≠b%n := by
  intro eq
  let z := a%n
  let d := b-a
  have zd : z<n := Nat.mod_lt _ (by omega)
  have D : d<n := short
  have dp : 0<d := by dsimp [d];omega
  have ab : a+d=b := by dsimp [d];omega
  have G : (z+d)%n=z := by
    change (a%n+d)%n=a%n
    rw [Nat.mod_add_mod,ab,eq]
  have S : z+d=(z+d)%n ∨ z+d=(z+d)%n+n :=
    mod_lt_double_cases _ _ (by omega)
  rw [G] at S
  omega

theorem reflected_residue_distinct {n : Nat} (base : Nat) (f : Bool)
    {a b : Nat} (hab : a<b) (hb : b≤n) (hshort : b-a<n) :
    (reflectedPhase n base f a)%n≠(reflectedPhase n base f b)%n := by
  unfold reflectedPhase
  simp only [residue_mod_double]
  cases f
  · simp only [Bool.false_eq_true,ite_false]
    exact mod_distinct_short (by omega) (by omega)
  · simp only [ite_true]
    exact Ne.symm (mod_distinct_short (by omega) (by omega))

theorem punctured_phase_max_gap {n : Nat} (nh : 3≤n) (o₁ o₂ base : Nat)
    (f : Bool) (i j : Nat) (ij : i<j) (jb : j≤n) (gap : 3<j-i) :
    ∃ k,i<k ∧ k<j ∧ puncturedGood n o₁ o₂ (reflectedPhase n base f k)=true := by
  let gen := fun k=>reflectedPhase n base f k%n
  have a : gen (i+1)≠gen (i+2) :=
    reflected_residue_distinct base f (by omega) (by omega) (by omega)
  have b : gen (i+1)≠gen (i+3) :=
    reflected_residue_distinct base f (by omega) (by omega) (by omega)
  have c : gen (i+2)≠gen (i+3) :=
    reflected_residue_distinct base f (by omega) (by omega) (by omega)
  have C (k : Nat) (x : gen k≠o₁%n) (y : gen k≠o₂%n) :
      puncturedGood n o₁ o₂ (reflectedPhase n base f k)=true := by
    unfold puncturedGood
    change (gen k != o₁%n) && (gen k != o₂%n)=true
    simp [x,y]
  by_cases a0 : gen (i+1)=o₁%n <;> by_cases b0 : gen (i+1)=o₂%n
  · exact ⟨i+2,by omega,by omega,C _ (by omega) (by omega)⟩
  · by_cases e : gen (i+2)=o₂%n
    · exact ⟨i+3,by omega,by omega,C _ (by omega) (by omega)⟩
    · exact ⟨i+2,by omega,by omega,C _ (by omega) e⟩
  · by_cases e : gen (i+2)=o₁%n
    · exact ⟨i+3,by omega,by omega,C _ (by omega) (by omega)⟩
    · exact ⟨i+2,by omega,by omega,C _ e (by omega)⟩
  · exact ⟨i+1,by omega,by omega,C _ a0 b0⟩

theorem reflected_anchor_zero (n base : Nat) (f : Bool) :
    reflectedPhase n base f 0%n=base%n := by
  unfold reflectedPhase
  rw [residue_mod_double]
  cases f <;> simp [Nat.two_mul,←Nat.add_assoc]

theorem reflected_anchor_end (n base : Nat) (f : Bool) :
    reflectedPhase n base f n%n=base%n := by
  unfold reflectedPhase
  rw [residue_mod_double]
  cases f <;> simp [show 2*n-n=n by omega]

#print axioms actual_dual_grid_phase_generic
#print axioms punctured_phase_max_gap
end GeneralOddShell
