import N1155PrimitiveRealVertex
import DigonCanonicalOrbits1155

namespace N1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000
open N235 (point_ext cmul_assoc cmul_one_right cmul_one_left cpow_add cpow_norm)
open Lean.Grind Std IntCap AwgnCompletion
local notation "R" => RatCompletion

def PointConj (p : Point R) : Point R := ⟨p.x,-p.y⟩
noncomputable def Sym (a : Point R) (k : Nat) (flip : Bool) (p : Point R) : Point R :=
  (a.cpow k).cmul (if flip then PointConj p else p)

def SymIx (k : Nat) (flip : Bool) (j : Nat) : Nat :=
  if flip then (k+1155-j)%1155 else (k+j)%1155

theorem conj_cmul (a b : Point R) :
    PointConj (a.cmul b) = (PointConj a).cmul (PointConj b) := by
  apply point_ext <;> grind [PointConj,Point.cmul]

theorem conj_invol (a : Point R) : PointConj (PointConj a)=a := by
  apply point_ext <;> grind [PointConj]

theorem mul_conj_of_unit (a : Point R) (h : a.normSq=1) :
    a.cmul (PointConj a)=Point.one := by
  apply point_ext <;> grind [PointConj,Point.cmul,Point.normSq,Point.one]

theorem pow_mult_period (a : Point R) (h : a.cpow 1155=Point.one) (j : Nat) :
    a.cpow (1155*j)=Point.one := by
  induction j with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,cpow_add,ih,h,cmul_one_left]

theorem pow_mod_period (a : Point R) (h : a.cpow 1155=Point.one) (j : Nat) :
    a.cpow (j%1155)=a.cpow j := by
  have e := cpow_add a (j%1155) (1155*(j/1155))
  rw [pow_mult_period a h,cmul_one_right,Nat.mod_add_div] at e
  exact e.symm

theorem conj_pow_period (a : Point R) (hu : a.normSq=1) (h : a.cpow 1155=Point.one)
    (j : Nat) (hj : j≤1155) :
    PointConj (a.cpow j)=a.cpow (1155-j) := by
  have mon := cpow_add a j (1155-j)
  have H : j+(1155-j)=1155 := by omega
  rw [H,h] at mon
  calc
    PointConj (a.cpow j) =
      (PointConj (a.cpow j)).cmul ((a.cpow j).cmul (a.cpow (1155-j))) := by rw [← mon,cmul_one_right]
    _ = ((PointConj (a.cpow j)).cmul (a.cpow j)).cmul (a.cpow (1155-j)) := (cmul_assoc _ _ _).symm
    _ = a.cpow (1155-j) := by
      have T : (PointConj (a.cpow j)).cmul (a.cpow j)=Point.one := by
        have k := mul_conj_of_unit (PointConj (a.cpow j)) (by
          have ee : (PointConj (a.cpow j)).normSq=(a.cpow j).normSq := by grind [PointConj,Point.normSq]
          rw [ee,cpow_norm,hu,Semiring.one_pow])
        rwa [conj_invol] at k
      rw [T,cmul_one_left]

theorem symmetry_indexes (a : Point R) (hu : a.normSq=1) (h : a.cpow 1155=Point.one)
    (k j : Nat) (hj : j<1155) (flip : Bool) :
    Sym a k flip (a.cpow j)=a.cpow (SymIx k flip j) := by
  cases flip
  · change (a.cpow k).cmul (a.cpow j)=a.cpow ((k+j)%1155)
    rw [pow_mod_period a h,cpow_add]
  · change (a.cpow k).cmul (PointConj (a.cpow j))=a.cpow ((k+1155-j)%1155)
    rw [pow_mod_period a h,conj_pow_period a hu h j (by omega),← cpow_add]
    have e : k+(1155-j)=k+1155-j := by omega
    rw [e]

theorem symIx_lt (k j : Nat) (f : Bool) : SymIx k f j<1155 := by
  cases f <;> simp only [SymIx, Bool.false_eq_true, ite_false,ite_true] <;> omega

theorem symIx_injective {k i j : Nat} (f : Bool) (hi : i<1155) (hj : j<1155)
    (h : SymIx k f i=SymIx k f j) : i=j := by
  cases f <;> simp only [SymIx, Bool.false_eq_true, ite_false,ite_true] at h <;> omega

theorem lifted_labels (k : Nat) (flip : Bool) (_hk : k<1155) :
    let J i := SymIx (if flip then k+22 else k) flip i
    let L := (DigonCanonicalOrbits1155.chord (J 0) (J 22),
      DigonCanonicalOrbits1155.chord (J 214) (J 1153))
    L = if flip then DigonCanonicalOrbits1155.liftB k else DigonCanonicalOrbits1155.liftA k := by
  cases flip
  · simp only [Bool.false_eq_true,ite_false,SymIx,DigonCanonicalOrbits1155.chord,
      DigonCanonicalOrbits1155.liftA,DigonCanonicalOrbits1155.rotate,Nat.mod_mod]
    congr 2 <;> omega
  · simp only [ite_true,SymIx,DigonCanonicalOrbits1155.chord,
      DigonCanonicalOrbits1155.liftB,DigonCanonicalOrbits1155.rotate,Nat.mod_mod]
    congr 2 <;> omega

#print axioms symmetry_indexes
#print axioms lifted_labels
end N1155
