import Rows

namespace DivisorFold

def triangularColumns (n : Nat) : List Nat :=
  (List.range (2*n+1)).filter (fun j=>decide (j*(j+1)≤2*n))

def cutoff (n : Nat) : Nat := (triangularColumns n).getLastD 0

theorem last_upper (L : List Nat) (h : L.Pairwise (·<·)) (d : Nat) (m : d∈L) :
    d ≤ L.getLastD 0 := by
  induction L generalizing d with
  | nil => contradiction
  | cons a A ih =>
    cases A with
    | nil =>
      have e : d=a := by simpa using m
      subst d
      simp
    | cons b B =>
      have ha := List.pairwise_cons.mp h
      rw [List.getLastD_cons]
      change d ≤ (b::B).getLastD a
      have eq : (b::B).getLastD a=(b::B).getLastD 0 := by
        simp only [List.getLastD_cons]
      rw [eq]
      rcases List.mem_cons.mp m with e|e
      · subst d
        have mb : b∈b::B := by simp
        exact Nat.le_trans (Nat.le_of_lt (ha.1 b mb)) (ih (d := b) ha.2 mb)
      · exact ih ha.2 _ e

theorem cutoff_spec (n : Nat) (hn : 0<n) : Cut n (cutoff n) := by
  let L := triangularColumns n
  have in0 : 0∈L := by simp [L,triangularColumns,List.mem_filter,List.mem_range]
  have N : L≠[] := fun h=>by simp [h] at in0
  have M : cutoff n ∈L := by
    obtain ⟨a,A,Eq⟩ := List.exists_cons_of_ne_nil N
    change L.getLastD 0 ∈L
    rw [Eq,List.getLastD_cons]
    exact List.getLastD_mem_cons
  have B : cutoff n≤2*n ∧ cutoff n*(cutoff n+1)≤2*n := by
    simp only [L,triangularColumns,List.mem_filter,List.mem_range,decide_eq_true_eq] at M
    omega
  refine ⟨B.2,?_⟩
  apply Classical.byContradiction
  intro bad
  have A : cutoff n<2*n := by
    by_cases E : cutoff n=2*n
    · have X : 2*n*1<2*n*(2*n+1) :=
        Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      rw [Nat.mul_one] at X
      have H := B.2
      rw [E] at H
      omega
    · omega
  have y : cutoff n+1∈L := by
    simp only [L,triangularColumns,List.mem_filter,List.mem_range,decide_eq_true_eq]
    refine ⟨by omega,?_⟩
    rw [show cutoff n+1+1=cutoff n+2 by omega]
    omega
  have sort : L.Pairwise (·<·) := List.pairwise_lt_range.filter _
  have T := last_upper L sort _ y
  change cutoff n+1≤cutoff n at T
  omega

theorem up_at_most_one (n r k : Nat) (hn : 0<n) (K : 0<k) (Kr : k≤2*r) :
    folded (divisors n) r k - folded (divisors n) r (k-1) ≤ 1 := by
  let D := divisors n
  have E (j : Nat) (j0 : 0<j) :=
    divisor_width_delta n j D hn j0 (divisors_nodup n) (fun e=>mem_divisors n e hn)
  by_cases H : k≤r
  · rw [folded,folded,ite_eq_left H,ite_eq_left (by omega : k-1≤r)]
    change width D k-width D (k-1)≤1
    have M := E k K
    split at M <;> split at M <;> omega
  · by_cases C : k=r+1
    · rw [folded,folded,ite_eq_right H,ite_eq_left (by omega : k-1≤r)]
      have I : 2*r+1-k=k-1 := by omega
      rw [I]
      omega
    · have M := E (2*r+2-k) (by omega)
      have q : 2*r+2-k-1=2*r+1-k := by omega
      rw [q] at M
      rw [folded,folded,ite_eq_right H,ite_eq_right (by omega : ¬k-1≤r)]
      have X : 2*r+1-(k-1)=2*r+2-k := by omega
      rw [X]
      change width D (2*r+1-k)-width D (2*r+2-k) ≤ 1
      split at M <;> split at M <;> omega

/-- A zero-weight object stays in its block. A positive-weight object
may start a new block. Both raw rows can be counted without filtering. -/
def flaggedCounts : Nat → List (Bool×Bool) → List Nat
  | z,[] => if z=0 then [] else [z]
  | z,(false,_)::xs => flaggedCounts z xs
  | z,(true,false)::xs => flaggedCounts (z+1) xs
  | z,(true,true)::xs => if z=0 then flaggedCounts 1 xs else z::flaggedCounts 1 xs

theorem filtered_count (L : List Nat) (keep start : Nat→Bool) (z : Nat) :
    flaggedCounts z (L.map (fun d=>(keep d,start d))) =
      countRuns z ((L.filter keep).map start) := by
  induction L generalizing z with
  | nil => rfl
  | cons d L ih =>
    cases a : keep d <;> cases b : start d <;>
      simp [flaggedCounts,countRuns,a,b,ih]

def rawGeomRowAt (n r : Nat) : List Nat :=
  let D := divisors n
  flaggedCounts 0 ((List.range (2*r+1)).map (fun k =>
    (decide (0<k ∧ folded D r (k-1)<folded D r k), runFlag D r k)))

theorem scan_geometric (n r : Nat) : rawGeomRowAt n r=geometricRowAt n r := by
  unfold rawGeomRowAt geometricRowAt rises
  exact filtered_count _ _ _ _

def adjacentTags : Nat → List Nat → List (Bool×Bool)
  | _,[] => []
  | prev,d::L => (decide (d%2=1),decide (2*prev<d))::adjacentTags d L

theorem gap_flag_adjacent (n d prev : Nat) (hn : 0<n) (d0 : 0<d) (pd : prev<d)
    (priv : prev=0 ∨ prev∣n) (max : ∀ e,e∣n → e<d → e≤prev) :
    gapFlag (divisors n) d=decide (2*prev<d) := by
  have E := left_zero_gap n d (divisors n) (fun e=>mem_divisors n e hn) d0
  have other : First n d ↔ 2*prev<d := by
    constructor
    · intro H
      rcases priv with p|p
      · omega
      · exact H prev p pd
    · intro P e ed el
      have Z := max e ed el
      omega
  have use := E.trans other
  simp only [gapFlag,use]

theorem adjacent_matches (n : Nat) (hn : 0<n) (L : List Nat) (prev : Nat)
    (sorted : L.Pairwise (·<·)) (pd : ∀ d∈L,prev<d)
    (prv : prev=0 ∨ prev∣n) (mem : ∀ d∈L,d∣n)
    (cover : ∀ e,e∣n → e≤prev ∨ e∈L) :
    adjacentTags prev L =
    L.map (fun d=>(decide (d%2=1),gapFlag (divisors n) d)) := by
  induction L generalizing prev with
  | nil => rfl
  | cons d L ih =>
    have rel := List.pairwise_cons.mp sorted
    have D := mem d (by simp)
    have pD := pd d (by simp)
    have max (e : Nat) (ed : e∣n) (ez : e<d) : e≤prev := by
      rcases cover e ed with h|h
      · exact h
      · rcases List.mem_cons.mp h with eq|eq
        · omega
        · have lt := rel.1 e eq
          omega
    have E := gap_flag_adjacent n d prev hn (div_pos_of_dvd n d hn D) pD prv max
    have smaller : ∀ e,e∣n → e≤d ∨ e∈L := by
      intro e em
      rcases cover e em with a|a
      · exact Or.inl (by omega)
      · rcases List.mem_cons.mp a with h|h
        · exact Or.inl (by omega)
        · exact Or.inr h
    simp only [adjacentTags,List.map_cons,E]
    rw [ih d rel.2 rel.1 (Or.inr D) (fun x xm=>mem x (List.mem_cons_of_mem _ xm)) smaller]

def rawDivisorRow (n : Nat) : List Nat := flaggedCounts 0 (adjacentTags 0 (divisors n))

theorem scan_divisors (n : Nat) (hn : 0<n) : rawDivisorRow n=divisorRow n := by
  unfold rawDivisorRow divisorRow odds
  rw [adjacent_matches n hn _ 0 (divisors_sorted n)]
  · exact filtered_count _ _ _ _
  · intro d dm
    exact div_pos_of_dvd n d hn ((mem_divisors n d hn).mp dm)
  · exact Or.inl rfl
  · intro d dm
    exact (mem_divisors n d hn).mp dm
  · intro e ed
    exact Or.inr ((mem_divisors n e hn).mpr ed)

theorem even_not_gap (n d : Nat) (hn : 0<n) (D : d∣n) (E : d%2=0) :
    ¬First n d := by
  intro H
  have dd : d/2∣n := by
    apply Nat.dvd_trans _ D
    exact ⟨2,by omega⟩
  have dp := div_pos_of_dvd n d hn D
  have bz := H (d/2) dd (by omega)
  omega

def rawGeomRow (n : Nat) : List Nat := rawGeomRowAt n (cutoff n)

/-- The whole irregular rows coincide, with no size or index bound. -/
theorem A384225_eq_A280940 (n : Nat) (hn : 0<n) :
    rawDivisorRow n=rawGeomRow n := by
  rw [scan_divisors n hn,rawGeomRow,scan_geometric,
      equal_rows n (cutoff n) hn (cutoff_spec n hn)]

end DivisorFold
