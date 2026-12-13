import CanonicalRunReplay

namespace A359009.RangeTree
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay

inductive Tree where
  | leaf (data : Vec)
  | node (size leftSize : Nat) (cache : Vec) (left right : Tree)

def size : Tree→Nat
  | .leaf _=>1
  | .node n _ _ _ _=>n

def box : Tree→Vec
  | .leaf v=>v
  | .node _ _ v _ _=>v

def wf : Tree→Prop
  | .leaf _ => True
  | .node n k v l r=>k=size l∧n=k+size r∧v=vh (box l) (box r)∧wf l∧wf r

instance decWF (T : Tree) : Decidable (wf T) :=
  match T with
  | .leaf _ => isTrue trivial
  | .node _ _ _ l r =>
    let _ := decWF l
    let _ := decWF r
    inferInstanceAs (Decidable (_∧_∧_∧wf l∧wf r))

def get : Tree→Nat→Vec
  | .leaf v,_=>v
  | .node _ k _ l r,i=>if i<k then get l i else get r (i-k)

def query : Tree→Nat→Nat→Vec
  | .leaf v,_,_=>v
  | .node n k v l r,a,b=>
    if a=0∧n≤b then v else
    if b≤k then query l a b else
    if k≤a then query r (a-k) (b-k) else
    vh (query l a b) (query r (a-k) (b-k))

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem box_sound (T : Tree) (H : wf T) (s : Int) (P : Nat→ComplexPair R)
    (C : ∀ i<size T,Covers s (get T i) (P i)) :
    ∀ i<size T,Covers s (box T) (P i) := by
  induction T generalizing P with
  | leaf v =>
    intro i I
    exact C i I
  | node n k v l r ih ih' =>
    obtain ⟨K,N,V,L,Q⟩ := H
    intro i I
    change i<n at I
    change Covers s v (P i)
    rw [V]
    by_cases B : i<k
    · have R (j : Nat) (J : j<size l) : Covers s (get l j) (P j) := by
        have E := C j (by change j<n; omega)
        simpa only [get,ite_eq_left (show j<k by omega)] using E
      have E := ih L P R i (by omega)
      exact ⟨hull_left E.1,hull_left E.2⟩
    · have R (j : Nat) (J : j<size r) : Covers s (get r j) (P (k+j)) := by
        have E := C (k+j) (by change k+j<n; omega)
        have W : k+j-k=j := by omega
        simpa only [get,ite_eq_right (show ¬k+j<k by omega),W] using E
      have E := ih' Q (fun j=>P (k+j)) R (i-k) (by omega)
      have B' : k+(i-k)=i := by omega
      rw [B'] at E
      exact ⟨hull_right E.1,hull_right E.2⟩

theorem query_sound (T : Tree) (H : wf T) (s : Int) (P : Nat→ComplexPair R)
    (C : ∀ i<size T,Covers s (get T i) (P i))
    (a b i : Nat) (A : a≤i) (B : i<b) (I : i<size T) :
    Covers s (query T a b) (P i) := by
  induction T generalizing P a b i with
  | leaf v => exact C i I
  | node n k v l r ih ih' =>
    obtain ⟨K,N,V,L,Q⟩ := H
    change i<n at I
    have Left (j : Nat) (J : j<size l) : Covers s (get l j) (P j) := by
      have E := C j (by change j<n; omega)
      simpa only [get,ite_eq_left (show j<k by omega)] using E
    have Right (j : Nat) (J : j<size r) : Covers s (get r j) (P (k+j)) := by
      have E := C (k+j) (by change k+j<n; omega)
      have W : k+j-k=j := by omega
      simpa only [get,ite_eq_right (show ¬k+j<k by omega),W] using E
    by_cases h : a=0∧n≤b
    · rw [query,ite_eq_left h]
      exact box_sound (.node n k v l r) ⟨K,N,V,L,Q⟩ s P C i I
    · rw [query,ite_eq_right h]
      by_cases G : b≤k
      · rw [ite_eq_left G]
        exact ih L P Left a b i A B (by omega)
      · rw [ite_eq_right G]
        by_cases R : k≤a
        · rw [ite_eq_left R]
          have E := ih' Q (fun j=>P (k+j)) Right (a-k) (b-k) (i-k) (by omega) (by omega) (by omega)
          have B' : k+(i-k)=i := by omega
          rwa [B'] at E
        · rw [ite_eq_right R]
          by_cases G' : i<k
          · have E := ih L P Left a b i A B (by omega)
            exact ⟨hull_left E.1,hull_left E.2⟩
          · have E := ih' Q (fun j=>P (k+j)) Right (a-k) (b-k) (i-k) (by omega) (by omega) (by omega)
            have B' : k+(i-k)=i := by omega
            rw [B'] at E
            exact ⟨hull_right E.1,hull_right E.2⟩

end A359009.RangeTree
