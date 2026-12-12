import Std

namespace A401089.FiveBucketProfile
/-- Codes 0–4 are actual labels. The value 5 denotes an absent index. -/
def labels (a b c d e : Fin 6) : List Nat := [a.val,b.val,c.val,d.val,e.val]

def reflected (xs : List Nat) : List Nat :=
  (List.range 5).zipWith (fun k v => if v<5 then (20+4*k-v)%5 else 5) xs

def occupancy (xs : List Nat) : List Nat :=
  (List.range 5).map (fun i => xs.count i)

def full (xs : List Nat) : Bool := (occupancy xs).all (·==1)

def noSingleton (xs : List Nat) : Bool := (occupancy xs).all (·!=1)

def good (xs : List Nat) : Bool := full xs || noSingleton xs

def doubles (xs : List Nat) : Bool := (occupancy xs).all (fun c => c==0 || c==2)

def size (xs : List Nat) : Nat := 5-xs.count 5

def admissibleProfile (xs : List Nat) : Bool :=
  let ys := reflected xs
  !(good xs && good ys) ||
    size xs==0 ||
    (size xs==4 && doubles xs && doubles ys) ||
    (size xs==5 && (full xs || full ys))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem profile (a : Fin 6) : ∀ b c d e : Fin 6, admissibleProfile (labels a b c d e)=true := by
  cases a with
  | mk value hv =>
    have hs : value=0 ∨ value=1 ∨ value=2 ∨ value=3 ∨ value=4 ∨ value=5 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · change ∀ b c d e : Fin 6, admissibleProfile (labels 0 b c d e)=true
      decide +kernel
    · change ∀ b c d e : Fin 6, admissibleProfile (labels 1 b c d e)=true
      decide +kernel
    · change ∀ b c d e : Fin 6, admissibleProfile (labels 2 b c d e)=true
      decide +kernel
    · change ∀ b c d e : Fin 6, admissibleProfile (labels 3 b c d e)=true
      decide +kernel
    · change ∀ b c d e : Fin 6, admissibleProfile (labels 4 b c d e)=true
      decide +kernel
    · change ∀ b c d e : Fin 6, admissibleProfile (labels 5 b c d e)=true
      decide +kernel


theorem full_iff (xs : List Nat) : full xs=true ↔ ∀ i, i<5 → xs.count i=1 := by
  simp [full,occupancy,List.all_map,List.all_eq_true]

theorem noSingleton_iff (xs : List Nat) : noSingleton xs=true ↔ ∀ i, i<5 → xs.count i≠1 := by
  simp [noSingleton,occupancy,List.all_map,List.all_eq_true]

theorem doubles_iff (xs : List Nat) : doubles xs=true ↔ ∀ i, i<5 → xs.count i=0 ∨ xs.count i=2 := by
  simp [doubles,occupancy,List.all_map,List.all_eq_true,Bool.or_eq_true]

theorem good_iff (xs : List Nat) : good xs=true ↔
    (∀ i, i<5 → xs.count i=1) ∨ (∀ i, i<5 → xs.count i≠1) := by
  rw [good,Bool.or_eq_true,full_iff,noSingleton_iff]

theorem profile_consequence (a b c d e : Fin 6)
    (hA : good (labels a b c d e)=true) (hB : good (reflected (labels a b c d e))=true) :
    let xs := labels a b c d e
    let ys := reflected xs
    size xs=0 ∨
    (size xs=4 ∧ (∀ i, i<5 → xs.count i=0 ∨ xs.count i=2) ∧
      (∀ i, i<5 → ys.count i=0 ∨ ys.count i=2)) ∨
    (size xs=5 ∧ ((∀ i, i<5 → xs.count i=1) ∨ (∀ i, i<5 → ys.count i=1))) := by
  have h := profile a b c d e
  simp only [admissibleProfile,hA,hB,Bool.and_self,Bool.not_true,Bool.false_or,
    Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,full_iff,doubles_iff] at h
  rcases h with h | h
  · exact h.elim Or.inl (fun h => Or.inr (Or.inl ⟨h.1.1,h.1.2,h.2⟩))
  · exact Or.inr (Or.inr h)

end A401089.FiveBucketProfile
