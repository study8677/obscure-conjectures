import CanonicalRowReplay

namespace A359009.CanonicalRunReplay
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay
open A359009.IntegerCensusBridge A359009.DigonCutCertificate A359009.RadicalPower

def hull (A B : Box) : Box := ⟨min A.lo B.lo,max A.hi B.hi⟩
def vh (A B : Vec) : Vec := (hull A.1 B.1,hull A.2 B.2)
def span (T : Array Vec) : Nat→Nat→Vec
  | 0,_ => zvec
  | 1,k => boxAt T k
  | w+2,k => vh (boxAt T k) (span T (w+1) (k+1))

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
attribute [local instance] Ring.intCast Semiring.natCast

theorem hull_left {s : Int} {A B : Box} {x : R} (X : Holds s A x) : Holds s (hull A B) x :=
  ⟨Std.le_trans (cast_le' _ _ min_le_left) X.1,
    Std.le_trans X.2 (cast_le' _ _ (Int.le_max_left _ _))⟩
theorem hull_right {s : Int} {A B : Box} {x : R} (X : Holds s B x) : Holds s (hull A B) x :=
  ⟨Std.le_trans (cast_le' _ _ min_le_right) X.1,
    Std.le_trans X.2 (cast_le' _ _ (Int.le_max_right _ _))⟩

theorem span_sound {s : Int} (T : Array Vec) (P : Nat→ComplexPair R) (n : Nat)
    (C : ∀ i<n,Covers s (boxAt T i) (P i))
    (w l j : Nat) (h : l≤j) (k : j<l+w) (jN : j<n) : Covers s (span T w l) (P j) := by
  induction w generalizing l with
  | zero => omega
  | succ w ih =>
    cases w with
    | zero =>
      have E : j=l := by omega
      subst j
      exact C l jN
    | succ w =>
      by_cases E : j=l
      · subst j
        exact ⟨hull_left (C l jN).1,hull_left (C l jN).2⟩
      · have H := ih (l+1) (by omega) (by omega)
        exact ⟨hull_right H.1,hull_right H.2⟩

def windowLabel (n a b l h e f : Nat) : Prop :=
  e<f∧f<n∧(e,f)≠(0,a)∧(e≠b∨f<l∨h≤f)
instance : Decidable (windowLabel n a b l h e f) :=
  inferInstanceAs (Decidable (_∧_∧_∧(_∨_∨_)))

def checkSpan (s : Int) (n : Nat) (T : Array Vec) (a b l h k : Nat) : Bool :=
  let O := boxAt T 0
  let A := boxAt T a
  let B := boxAt T b
  let C := span T (h-l) l
  let N := nbox O A B C
  decide (0<(vd s N N).lo) &&
  if k=0 then decide ((dbox s O A B C).hi≤0)
  else
    let e := k/n-1
    let f := k%n
    decide (windowLabel n a b l h e f) &&
    decide ((sbox s O A B C (boxAt T e) (boxAt T f)).hi<0)

theorem span_verdict {s : Int} (S : 0<s) (n : Nat) (T : Array Vec) (P : Nat→ComplexPair R)
    (V : ∀ i<n,Covers s (boxAt T i) (P i))
    (a b l h k : Nat) (ha : a<n) (hb : b<n)
    (K : checkSpan s n T a b l h k=true) (c : Nat) (cl : l≤c) (ch : c<h) (cn : c<n) :
    CutOrSingle n P a b c := by
  have O := V 0 (by omega)
  have A := V a ha
  have B := V b hb
  have C := span_sound T P n V (h-l) l c cl (by omega) cn
  unfold checkSpan at K
  dsimp only at K
  rw [Bool.and_eq_true] at K
  obtain ⟨J,K⟩ := K
  have NN := lower_pos S (norm_sound S (normal_sound O A B C)) (of_decide_eq_true J)
  intro x y NE h1 h2 h3 h4
  by_cases F : k=0
  · rw [ite_eq_left F] at K
    have D := upper_nonpos S (disc_sound S O A B C) (of_decide_eq_true K)
    exact False.elim (NE (excludes_two_crossings _ _ _ _ _ _ NN h1 h2 h3 h4 D))
  · rw [ite_eq_right F,Bool.and_eq_true] at K
    obtain ⟨L,H⟩ := K
    have W : windowLabel n a b l h (k/n-1) (k%n) := of_decide_eq_true L
    have E := V (k/n-1) (by have ⟨A,B,_,_⟩ := W; omega)
    have F := V (k%n) W.2.1
    have D := upper_negative s S _ _ (score_sound S O A B C E F) (of_decide_eq_true H)
    refine ⟨k/n-1,k%n,⟨W.1,W.2.1,W.2.2.1,?_⟩,negative_score_cut _ _ _ _ _ _ x y NN NE h1 h2 h3 h4 D⟩
    intro L'
    obtain ⟨I,J⟩ := Prod.mk.inj L'
    rcases W.2.2.2 with P|P|P <;> omega

def checkRuns (s : Int) (n : Nat) (T : Array Vec) (a b : Nat) :
    Nat→List (Nat×Nat)→Bool
  | l,[] => decide (l=n)
  | l,(h,k)::rest =>
    decide (l<h∧h≤n) && checkSpan s n T a b l h k && checkRuns s n T a b h rest

theorem runs_sound {s : Int} (S : 0<s) (n : Nat) (T : Array Vec) (P : Nat→ComplexPair R)
    (V : ∀ i<n,Covers s (boxAt T i) (P i))
    (a b : Nat) (ha : a<n) (hb : b<n)
    (L : List (Nat×Nat)) (l : Nat) (K : checkRuns s n T a b l L=true)
    (c : Nat) (cl : l≤c) (cn : c<n) : CutOrSingle n P a b c := by
  induction L generalizing l with
  | nil =>
    simp only [checkRuns,decide_eq_true_eq] at K
    omega
  | cons V' L ih =>
    rcases V' with ⟨h,k⟩
    simp only [checkRuns,Bool.and_eq_true,decide_eq_true_eq] at K
    obtain ⟨⟨_,J⟩,K⟩ := K
    by_cases ch : c<h
    · exact span_verdict S n T P V a b l h k ha hb J c cl ch cn
    · exact ih h K (by omega)


def checkTo (s : Int) (n stop : Nat) (T : Array Vec) (a b : Nat) :
    Nat→List (Nat×Nat)→Bool
  | l,[] => decide (l=stop)
  | l,(h,k)::rest =>
    decide (l<h∧h≤stop) && checkSpan s n T a b l h k && checkTo s n stop T a b h rest

theorem checkTo_sound {s : Int} (S : 0<s) (n stop : Nat) (T : Array Vec)
    (P : Nat→ComplexPair R) (V : ∀ i<n,Covers s (boxAt T i) (P i))
    (a b : Nat) (ha : a<n) (hb : b<n)
    (L : List (Nat×Nat)) (l : Nat) (K : checkTo s n stop T a b l L=true)
    (c : Nat) (cl : l≤c) (cn : c<n) (cs : c<stop) : CutOrSingle n P a b c := by
  induction L generalizing l with
  | nil =>
    simp only [checkTo,decide_eq_true_eq] at K
    omega
  | cons V' L ih =>
    rcases V' with ⟨h,k⟩
    simp only [checkTo,Bool.and_eq_true,decide_eq_true_eq] at K
    obtain ⟨⟨_,J⟩,K⟩ := K
    by_cases ch : c<h
    · exact span_verdict S n T P V a b l h k ha hb J c cl ch cn
    · exact ih h K (by omega)

def firstLabel (a b : Nat) := a+b
def pastLabel (n a b : Nat) := n-b+a+1

def verifyReduced (s : Int) (n first : Nat) (T : Array Vec)
    (M : Array (Array (List (Nat×Nat)))) : Bool :=
  (List.range M.size).all (fun k=>
    let a := first+k
    let rows := M[k]?.getD #[]
    (List.range n).all (fun b=>
      if a<b∧firstLabel a b<pastLabel n a b then
        checkTo s n (pastLabel n a b) T a b (firstLabel a b) (rows[b]?.getD [])
      else true))

theorem reduced_sound {s : Int} (S : 0<s) (n first : Nat) (T : Array Vec)
    (P : Nat→ComplexPair R) (V : ∀ i<n,Covers s (boxAt T i) (P i))
    (M : Array (Array (List (Nat×Nat)))) (K : verifyReduced s n first T M=true)
    (a b c : Nat) (L : first≤a) (U : a<first+M.size) (ab : a<b) (bc : b<c) (cn : c<n)
    (lc : firstLabel a b≤c) (uc : c<pastLabel n a b) : CutOrSingle n P a b c := by
  let j := a-first
  have J : j<M.size := by unfold j; omega
  have Q := List.all_eq_true.mp K j (List.mem_range.mpr J)
  have A : first+j=a := by unfold j; omega
  dsimp only at Q
  rw [A] at Q
  have E := List.all_eq_true.mp Q b (List.mem_range.mpr (by omega))
  have B : a<b∧firstLabel a b<pastLabel n a b := ⟨ab,by omega⟩
  rw [ite_eq_left B] at E
  exact checkTo_sound S n _ T P V a b (by omega) (by omega) _ _ E c lc cn uc

end A359009.CanonicalRunReplay
