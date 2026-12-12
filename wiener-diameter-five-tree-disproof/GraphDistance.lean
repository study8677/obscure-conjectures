import Std

namespace WienerDiameter

abbrev V := Fin 16
abbrev Adj := V → V → Bool
abbrev Metric := V → V → Nat

inductive Walk (A : Adj) : Nat → V → V → Prop where
  | nil (x : V) : Walk A 0 x x
  | cons {i : Nat} {x y z : V} (adj : A x y=true) (rest : Walk A i y z) :
      Walk A (i+1) x z

structure Simple (A : Adj) : Prop where
  symm : ∀ x y,A x y=A y x
  irreflexive : ∀ x,A x x=false

structure Exact (A : Adj) (D : Metric) : Prop where
  attains : ∀ x y,Walk A (D x y) x y
  minimal : ∀ x y k,Walk A k x y → D x y≤k

def DiameterFive (D : Metric) : Prop := (∀ x y,D x y≤5) ∧ ∃ x y,D x y=5

def vertices : List V := List.ofFn (fun x : V=>x)

theorem in_vertices (x : V) : x∈vertices := List.mem_ofFn.mpr ⟨x,rfl⟩

def sumV (f : V→Int) : Int := (vertices.map f).sum

def twiceWiener (D : Metric) : Int := sumV (fun x=>sumV (fun y=>D x y))

theorem walk_edge (A : Adj) {x y : V} (h : A x y=true) : Walk A 1 x y :=
  Walk.cons h (Walk.nil _)

theorem walk_append (A : Adj) (i j : Nat) (x y z : V)
    (L : Walk A i x y) (R : Walk A j y z) : Walk A (i+j) x z := by
  induction L with
  | nil => simpa using R
  | @cons k a b c edge rest ih =>
    rw [show k+1+j=k+j+1 by omega]
    exact Walk.cons edge (ih R)

theorem walk_reverse (A : Adj) (S : Simple A) (i : Nat) (x y : V)
    (w : Walk A i x y) : Walk A i y x := by
  induction w with
  | nil => exact Walk.nil _
  | @cons j a b c h rest ih =>
    have H : A b a=true := by rw [S.symm b a];exact h
    exact walk_append A j 1 c b a ih (walk_edge A H)

theorem exact_of_potentials (A : Adj) (D : Metric)
    (zero : ∀ x y,D x y=0 ↔ x=y)
    (lip : ∀ x y z,A x y=true → D x z≤D y z+1)
    (next : ∀ x y,x≠y → ∃ z,A x z=true ∧ D z y+1=D x y) :
    Exact A D := by
  constructor
  · intro x y
    have H (m : Nat) : ∀ x y,D x y=m → Walk A m x y := by
      induction m using Nat.strongRecOn with
      | ind m ih =>
        intro x y e
        by_cases q : x=y
        · subst y
          have z : D x x=0 := (zero x x).mpr rfl
          rw [z] at e
          subst m
          exact Walk.nil _
        · obtain ⟨z,adj,d⟩ := next x y q
          have W := Walk.cons adj (ih (D z y) (by omega) z y rfl)
          rwa [d,e] at W
    exact H (D x y) x y rfl
  · intro x y k h
    induction h with
    | nil z => simp [(zero z z).mpr rfl]
    | @cons j x z y adj rest ih =>
      have e := lip x z y adj
      omega

end WienerDiameter
