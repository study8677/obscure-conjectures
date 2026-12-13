import CapFixed
import FastTree235

namespace A359009.CapRunFast
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open A359009.RadicalPower FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open CapAlgebra CapFixed Vertices235
attribute [local instance] Ring.intCast Semiring.natCast

def X : Box := ⟨29240177853194,29240436410839⟩
def Y : Box := ⟨-122965889604,122965889604⟩
def SB : Vec := va (boxAt boxes 0) (boxAt boxes 2)
def WB : Vec := vs SB (va (boxAt boxes 18) (boxAt boxes 140))
theorem capDataVerified : tests s (boxAt boxes 0) (boxAt boxes 2) (boxAt boxes 18) (boxAt boxes 140) X Y :=
  by unfold tests; decide +kernel

def tagOk (i j k : Nat) (sgn : Int) : Bool :=
  if sgn=0 then decide (k=j+1∧((i,j)=(0,2)∨(i,j)=(18,140)))
  else
    let pw := capPow s SB WB X Y (RangeTree.get FastTree235.data i) (RangeTree.query FastTree235.data j k)
    if sgn=1 then decide (0<pw.lo) else decide (pw.hi<0)

def run (i : Nat) : Nat→List (Nat×Int)→Bool
  | j,[] => decide (j=235)
  | j,(k,t)::ds => decide (j<k∧k≤235) && tagOk i j k t && run i k ds

def block (first : Nat) (M : Array (List (Nat×Int))) : Bool :=
  (List.range M.size).all (fun t=>run (first+t) (first+t+1) (M[t]?.getD []))

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def center (P : Nat→ComplexPair R) := P 0+P 2
def normal (P : Nat→ComplexPair R) := center P-(P 18+P 140)

theorem rect {P : Nat→ComplexPair R} (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (p : ComplexPair R) (I : residual (P 0) (P 2) p≤0) (O : 0≤residual (P 18) (P 140) p) :
    Holds s X (coordX (center P) (normal P) p) ∧ Holds s Y (coordY (center P) (normal P) p) :=
  cap_rectangle (by decide) X Y (M 0 (by decide)) (M 2 (by decide))
    (M 18 (by decide)) (M 140 (by decide)) capDataVerified I O

theorem leaf_sound {P : Nat→ComplexPair R} (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (p : ComplexPair R) (I : residual (P 0) (P 2) p≤0) (O : 0≤residual (P 18) (P 140) p)
    (i j k : Nat) (G : i<235) (sgn : Int) (C : tagOk i j k sgn=true)
    (u : Nat) (L : j≤u) (U : u<k) (N : u<235)
    (e : (i,u)≠(0,2)) (f : (i,u)≠(18,140)) : residual (P i) (P u) p≠0 := by
  unfold tagOk at C
  by_cases J : sgn=0
  · rw [ite_eq_left J] at C
    have K : k=j+1∧((i,j)=(0,2)∨(i,j)=(18,140)) := of_decide_eq_true C
    have L' : u=j := by have := K.1; omega
    rw [L'] at e f
    exact False.elim (K.2.elim e f)
  · rw [ite_eq_right J] at C
    have A := va_sound (M 0 (by decide)) (M 2 (by decide))
    have B := vs_sound A (va_sound (M 18 (by decide)) (M 140 (by decide)))
    have V := FastTree235.tree_support P M
    have Q := RangeTree.query_sound FastTree235.data FastTree235.data_wf s P
      (fun i I=>V i (by rw [FastTree235.data_size] at I; exact I)) j k u L U
      (by rw [FastTree235.data_size]; exact N)
    obtain ⟨Rx,Ry⟩ := rect M p I O
    have E := cap_power_sound (by decide) A B (V i G) Q Rx Ry
    by_cases T : sgn=1
    · rw [ite_eq_left T] at C
      have F := lower_pos (by decide) E (of_decide_eq_true C)
      intro H
      change 0<norm (normal P)*residual (P i) (P u) p at F
      rw [H,Semiring.mul_zero] at F
      exact (Preorder.lt_irrefl _) F
    · rw [ite_eq_right T] at C
      have F := upper_negative s (by decide) _ _ E (of_decide_eq_true C)
      intro H
      change norm (normal P)*residual (P i) (P u) p<0 at F
      rw [H,Semiring.mul_zero] at F
      exact (Preorder.lt_irrefl _) F

theorem run_sound {P : Nat→ComplexPair R} (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (p : ComplexPair R) (I : residual (P 0) (P 2) p≤0) (O : 0≤residual (P 18) (P 140) p)
    (i : Nat) (G : i<235) (D : List (Nat×Int)) (j : Nat) (C : run i j D=true)
    (u : Nat) (L : j≤u) (U : u<235)
    (e : (i,u)≠(0,2)) (f : (i,u)≠(18,140)) : residual (P i) (P u) p≠0 := by
  induction D generalizing j with
  | nil =>
    simp only [run,decide_eq_true_eq] at C
    omega
  | cons head tail ih =>
    rcases head with ⟨h,t⟩
    simp only [run,Bool.and_eq_true,decide_eq_true_eq] at C
    obtain ⟨⟨_,K⟩,Cr⟩ := C
    by_cases hu : u<h
    · exact leaf_sound M p I O i j h G t K u L hu U e f
    · exact ih h Cr (by omega)

theorem block_sound {P : Nat→ComplexPair R} (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (p : ComplexPair R) (I : residual (P 0) (P 2) p≤0) (O : 0≤residual (P 18) (P 140) p)
    (first : Nat) (D : Array (List (Nat×Int))) (K : block first D=true)
    (i j : Nat) (L : first≤i) (U : i<first+D.size) (G : i<j) (N : j<235)
    (e : (i,j)≠(0,2)) (f : (i,j)≠(18,140)) : residual (P i) (P j) p≠0 := by
  let k := i-first
  have W : k<D.size := by unfold k; omega
  unfold block at K
  have C := List.all_eq_true.mp K k (List.mem_range.mpr W)
  have E : first+k=i := by unfold k; omega
  rw [E] at C
  exact run_sound M p I O i (by omega) _ _ C j (by omega) N e f

end A359009.CapRunFast
