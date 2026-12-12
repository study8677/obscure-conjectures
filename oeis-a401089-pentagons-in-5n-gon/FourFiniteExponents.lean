import FixedRootTables

namespace A401089.FourFiniteExponents
open Lean.Grind PolynomialFrobenius RootCharacterSum FixedRootTables
attribute [local instance] Ring.intCast Semiring.natCast

def tab1 : Array Int := #[1,128,16384,2097152,2080895,-1,-128,-16384,-2097152,-2080895]

def tab3 : Array Int := #[1,128,16384,2097152,268435456,34359738368,4398046511104,562949953421312,-562915323150465,567347997818881,34359738367,4398046510976,562949953404928,-562915325247617,567347729383425,-1,-128,-16384,-2097152,-268435456,-34359738368,-4398046511104,-562949953421312,562915323150465,-567347997818881,-34359738367,-4398046510976,-562949953404928,562915325247617,-567347729383425]

def table (D : Nat) := if D=1 then tab1 else tab3
def value (D k : Nat) : Int := (table D)[k]!
def opposite (D k e : Nat) : Nat := (8*D*k+10*D-e)%(10*D)
def first (D a b c : Nat) : Int := value D 0+value D a+value D b+value D c
def second (D a b c : Nat) : Int :=
  first D (opposite D 1 a) (opposite D 2 b) (opposite D 4 c)
def shape (D a b c : Nat) : Prop :=
  (a=2*D ∧ b=5*D ∧ c=7*D) ∨ (a=6*D ∧ b=D ∧ c=5*D)

instance (D a b c : Nat) : Decidable (shape D a b c) := by unfold shape; infer_instance

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem table1_exact : ∀ i : Fin 10, value 1 i.val=packedPower false 1 i.val := by decide +kernel
theorem table3_exact : ∀ i : Fin 30, value 3 i.val=packedPower false 3 i.val := by decide +kernel
theorem value_exact (D i : Nat) (hD : D=1 ∨ D=3) (hi : i<10*D) :
    value D i=packedPower false D i := by
  rcases hD with rfl | rfl
  · exact table1_exact ⟨i,hi⟩
  · exact table3_exact ⟨i,hi⟩
theorem shape1 : ∀ a b c : Fin 10,
    (first 1 a.val b.val c.val=0 ∧ second 1 a.val b.val c.val=0) ↔
      shape 1 a.val b.val c.val := by decide +kernel

theorem shape3_0 : ∀ b c : Fin 30,
    (first 3 0 b.val c.val=0 ∧ second 3 0 b.val c.val=0) ↔ shape 3 0 b.val c.val := by decide +kernel

theorem shape3_1 : ∀ b c : Fin 30,
    (first 3 1 b.val c.val=0 ∧ second 3 1 b.val c.val=0) ↔ shape 3 1 b.val c.val := by decide +kernel

theorem shape3_2 : ∀ b c : Fin 30,
    (first 3 2 b.val c.val=0 ∧ second 3 2 b.val c.val=0) ↔ shape 3 2 b.val c.val := by decide +kernel

theorem shape3_3 : ∀ b c : Fin 30,
    (first 3 3 b.val c.val=0 ∧ second 3 3 b.val c.val=0) ↔ shape 3 3 b.val c.val := by decide +kernel

theorem shape3_4 : ∀ b c : Fin 30,
    (first 3 4 b.val c.val=0 ∧ second 3 4 b.val c.val=0) ↔ shape 3 4 b.val c.val := by decide +kernel

theorem shape3_5 : ∀ b c : Fin 30,
    (first 3 5 b.val c.val=0 ∧ second 3 5 b.val c.val=0) ↔ shape 3 5 b.val c.val := by decide +kernel

theorem shape3_6 : ∀ b c : Fin 30,
    (first 3 6 b.val c.val=0 ∧ second 3 6 b.val c.val=0) ↔ shape 3 6 b.val c.val := by decide +kernel

theorem shape3_7 : ∀ b c : Fin 30,
    (first 3 7 b.val c.val=0 ∧ second 3 7 b.val c.val=0) ↔ shape 3 7 b.val c.val := by decide +kernel

theorem shape3_8 : ∀ b c : Fin 30,
    (first 3 8 b.val c.val=0 ∧ second 3 8 b.val c.val=0) ↔ shape 3 8 b.val c.val := by decide +kernel

theorem shape3_9 : ∀ b c : Fin 30,
    (first 3 9 b.val c.val=0 ∧ second 3 9 b.val c.val=0) ↔ shape 3 9 b.val c.val := by decide +kernel

theorem shape3_10 : ∀ b c : Fin 30,
    (first 3 10 b.val c.val=0 ∧ second 3 10 b.val c.val=0) ↔ shape 3 10 b.val c.val := by decide +kernel

theorem shape3_11 : ∀ b c : Fin 30,
    (first 3 11 b.val c.val=0 ∧ second 3 11 b.val c.val=0) ↔ shape 3 11 b.val c.val := by decide +kernel

theorem shape3_12 : ∀ b c : Fin 30,
    (first 3 12 b.val c.val=0 ∧ second 3 12 b.val c.val=0) ↔ shape 3 12 b.val c.val := by decide +kernel

theorem shape3_13 : ∀ b c : Fin 30,
    (first 3 13 b.val c.val=0 ∧ second 3 13 b.val c.val=0) ↔ shape 3 13 b.val c.val := by decide +kernel

theorem shape3_14 : ∀ b c : Fin 30,
    (first 3 14 b.val c.val=0 ∧ second 3 14 b.val c.val=0) ↔ shape 3 14 b.val c.val := by decide +kernel

theorem shape3_15 : ∀ b c : Fin 30,
    (first 3 15 b.val c.val=0 ∧ second 3 15 b.val c.val=0) ↔ shape 3 15 b.val c.val := by decide +kernel

theorem shape3_16 : ∀ b c : Fin 30,
    (first 3 16 b.val c.val=0 ∧ second 3 16 b.val c.val=0) ↔ shape 3 16 b.val c.val := by decide +kernel

theorem shape3_17 : ∀ b c : Fin 30,
    (first 3 17 b.val c.val=0 ∧ second 3 17 b.val c.val=0) ↔ shape 3 17 b.val c.val := by decide +kernel

theorem shape3_18 : ∀ b c : Fin 30,
    (first 3 18 b.val c.val=0 ∧ second 3 18 b.val c.val=0) ↔ shape 3 18 b.val c.val := by decide +kernel

theorem shape3_19 : ∀ b c : Fin 30,
    (first 3 19 b.val c.val=0 ∧ second 3 19 b.val c.val=0) ↔ shape 3 19 b.val c.val := by decide +kernel

theorem shape3_20 : ∀ b c : Fin 30,
    (first 3 20 b.val c.val=0 ∧ second 3 20 b.val c.val=0) ↔ shape 3 20 b.val c.val := by decide +kernel

theorem shape3_21 : ∀ b c : Fin 30,
    (first 3 21 b.val c.val=0 ∧ second 3 21 b.val c.val=0) ↔ shape 3 21 b.val c.val := by decide +kernel

theorem shape3_22 : ∀ b c : Fin 30,
    (first 3 22 b.val c.val=0 ∧ second 3 22 b.val c.val=0) ↔ shape 3 22 b.val c.val := by decide +kernel

theorem shape3_23 : ∀ b c : Fin 30,
    (first 3 23 b.val c.val=0 ∧ second 3 23 b.val c.val=0) ↔ shape 3 23 b.val c.val := by decide +kernel

theorem shape3_24 : ∀ b c : Fin 30,
    (first 3 24 b.val c.val=0 ∧ second 3 24 b.val c.val=0) ↔ shape 3 24 b.val c.val := by decide +kernel

theorem shape3_25 : ∀ b c : Fin 30,
    (first 3 25 b.val c.val=0 ∧ second 3 25 b.val c.val=0) ↔ shape 3 25 b.val c.val := by decide +kernel

theorem shape3_26 : ∀ b c : Fin 30,
    (first 3 26 b.val c.val=0 ∧ second 3 26 b.val c.val=0) ↔ shape 3 26 b.val c.val := by decide +kernel

theorem shape3_27 : ∀ b c : Fin 30,
    (first 3 27 b.val c.val=0 ∧ second 3 27 b.val c.val=0) ↔ shape 3 27 b.val c.val := by decide +kernel

theorem shape3_28 : ∀ b c : Fin 30,
    (first 3 28 b.val c.val=0 ∧ second 3 28 b.val c.val=0) ↔ shape 3 28 b.val c.val := by decide +kernel

theorem shape3_29 : ∀ b c : Fin 30,
    (first 3 29 b.val c.val=0 ∧ second 3 29 b.val c.val=0) ↔ shape 3 29 b.val c.val := by decide +kernel

theorem finite_four (D a b c : Nat) (hD : D=1 ∨ D=3)
    (ha : a<10*D) (hb : b<10*D) (hc : c<10*D) :
    (first D a b c=0 ∧ second D a b c=0) ↔ shape D a b c := by
  rcases hD with rfl | rfl
  · exact shape1 ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩
  · have H : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 ∨ a=14 ∨ a=15 ∨ a=16 ∨ a=17 ∨ a=18 ∨ a=19 ∨ a=20 ∨ a=21 ∨ a=22 ∨ a=23 ∨ a=24 ∨ a=25 ∨ a=26 ∨ a=27 ∨ a=28 ∨ a=29 := by omega
    rcases H with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact shape3_0 ⟨b,hb⟩ ⟨c,hc⟩
    · exact shape3_1 ⟨b,hb⟩ ⟨c,hc⟩
    · exact shape3_2 ⟨b,hb⟩ ⟨c,hc⟩
    · exact shape3_3 ⟨b,hb⟩ ⟨c,hc⟩
    · exact shape3_4 ⟨b,hb⟩ ⟨c,hc⟩
    · exact shape3_5 ⟨b,hb⟩ ⟨c,hc⟩
    · exact shape3_6 ⟨b,hb⟩ ⟨c,hc⟩
    · exact shape3_7 ⟨b,hb⟩ ⟨c,hc⟩
    · exact shape3_8 ⟨b,hb⟩ ⟨c,hc⟩
    · exact shape3_9 ⟨b,hb⟩ ⟨c,hc⟩
    · exact shape3_10 ⟨b,hb⟩ ⟨c,hc⟩
    · exact shape3_11 ⟨b,hb⟩ ⟨c,hc⟩
    · exact shape3_12 ⟨b,hb⟩ ⟨c,hc⟩
    · exact shape3_13 ⟨b,hb⟩ ⟨c,hc⟩
    · exact shape3_14 ⟨b,hb⟩ ⟨c,hc⟩
    · exact shape3_15 ⟨b,hb⟩ ⟨c,hc⟩
    · exact shape3_16 ⟨b,hb⟩ ⟨c,hc⟩
    · exact shape3_17 ⟨b,hb⟩ ⟨c,hc⟩
    · exact shape3_18 ⟨b,hb⟩ ⟨c,hc⟩
    · exact shape3_19 ⟨b,hb⟩ ⟨c,hc⟩
    · exact shape3_20 ⟨b,hb⟩ ⟨c,hc⟩
    · exact shape3_21 ⟨b,hb⟩ ⟨c,hc⟩
    · exact shape3_22 ⟨b,hb⟩ ⟨c,hc⟩
    · exact shape3_23 ⟨b,hb⟩ ⟨c,hc⟩
    · exact shape3_24 ⟨b,hb⟩ ⟨c,hc⟩
    · exact shape3_25 ⟨b,hb⟩ ⟨c,hc⟩
    · exact shape3_26 ⟨b,hb⟩ ⟨c,hc⟩
    · exact shape3_27 ⟨b,hb⟩ ⟨c,hc⟩
    · exact shape3_28 ⟨b,hb⟩ ⟨c,hc⟩
    · exact shape3_29 ⟨b,hb⟩ ⟨c,hc⟩

theorem four_exact_shape {A : Type} [CommRing A]
    (x : A) (D a b c : Nat) (hD : D=1 ∨ D=3) (hx : IsExactRoot x (10*D))
    (hInt : ∀ i : Int, i≠0 → (i:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (ha : a<10*D) (hb : b<10*D) (hc : c<10*D)
    (hL : sumR [0,a,b,c] (fun j => x^j)=0)
    (hR : sumR [0,opposite D 1 a,opposite D 2 b,opposite D 4 c] (fun j => x^j)=0) :
    shape D a b c := by
  have hP : 0<10*D := by omega
  have bounds (a b c : Nat) (ha : a<10*D) (hb : b<10*D) (hc : c<10*D) :
      ∀ j∈[0,a,b,c],j<rootOrder false D := by
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl <;> assumption
  have left := (packed_zero_iff_root_sum false D hD x hx hInt dom [0,a,b,c]
    (by simp) (bounds a b c ha hb hc)).mpr hL
  have right := (packed_zero_iff_root_sum false D hD x hx hInt dom
    [0,opposite D 1 a,opposite D 2 b,opposite D 4 c]
    (by simp) (bounds _ _ _ (Nat.mod_lt _ hP) (Nat.mod_lt _ hP) (Nat.mod_lt _ hP))).mpr hR
  apply (finite_four D a b c hD ha hb hc).mp
  unfold first at *
  refine ⟨?_,?_⟩
  · rw [value_exact D 0 hD hP,value_exact D a hD ha,value_exact D b hD hb,value_exact D c hD hc]
    simpa [Int.add_assoc] using left
  · unfold second first
    rw [value_exact D 0 hD hP,value_exact D (opposite D 1 a) hD (Nat.mod_lt _ hP),
      value_exact D (opposite D 2 b) hD (Nat.mod_lt _ hP),value_exact D (opposite D 4 c) hD (Nat.mod_lt _ hP)]
    simpa [Int.add_assoc] using right

end A401089.FourFiniteExponents
