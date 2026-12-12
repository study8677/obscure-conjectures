import TruncationDynamics

namespace VincularFrontier

/-- The no-loss boundary recurrence, with a descending seed of size k. -/
def boundary (k : Nat) : Nat → Nat → Nat
  | 0,_ => 1
  | _,0 => 1
  | p+1,q+1 =>
      if p+1+q+1≤k then 1 else boundary k p (q+1)+boundary k (p+1) q
termination_by p q => p+q
decreasing_by all_goals omega

theorem boundary_symm (k p q : Nat) : boundary k p q=boundary k q p := by
  cases p with
  | zero => cases q <;> simp [boundary]
  | succ p =>
    cases q with
    | zero => simp [boundary]
    | succ q =>
      rw [boundary,boundary]
      by_cases h : p+1+q+1≤k
      · have hh : q+1+p+1≤k := by omega
        rw [ite_eq_left h,ite_eq_left hh]
      · have hh : ¬q+1+p+1≤k := by omega
        rw [ite_eq_right h,ite_eq_right hh,boundary_symm k p (q+1),boundary_symm k (p+1) q,Nat.add_comm]
termination_by p+q
decreasing_by all_goals omega

theorem boundary_below_seed (k p q : Nat) (h : p+q≤k) : boundary k p q=1 := by
  cases p with
  | zero => simp [boundary]
  | succ p =>
    cases q with
    | zero => simp [boundary]
    | succ q =>
      rw [boundary,ite_eq_left (show p+1+q+1≤k from by omega)]

/-- A distinguished block; d is its size minus one. -/
def singleBlock (k : Nat) : Nat → Nat → Nat
  | 0,_ => 1
  | d+1,0 => if d+2≤k then 0 else 1
  | d+1,s+1 =>
      if d+2+(s+1)≤k then 0
      else 1+((List.range (d+1)).map (fun j=>singleBlock k (j+1) s)).sum
termination_by _ s => s
decreasing_by omega

def diagonalSum (k p : Nat) : Nat → Nat
  | 0 => 1
  | q+1 => 1+((List.range p).map (fun j=>singleBlock k (j+1) q)).sum

theorem diagonalSum_zero (k q : Nat) : diagonalSum k 0 q=1 := by
  cases q <;> rfl

theorem singleBlock_below (k d s : Nat) (hd : 0<d) (h : d+1+s≤k) :
    singleBlock k d s=0 := by
  cases d with
  | zero => omega
  | succ d =>
    cases s with
    | zero => rw [singleBlock,ite_eq_left (show d+2≤k by omega)]
    | succ s => rw [singleBlock,ite_eq_left (show d+2+(s+1)≤k by omega)]

theorem diagonalSum_below (k p q : Nat) (h : p+q≤k) : diagonalSum k p q=1 := by
  cases q with
  | zero => rfl
  | succ q =>
    simp only [diagonalSum]
    have e : ((List.range p).map (fun j=>singleBlock k (j+1) q))=
        (List.range p).map (fun _=>0) := by
      apply List.map_congr_left
      intro j hj
      have lt := List.mem_range.mp hj
      exact singleBlock_below k (j+1) q (by omega) (by omega)
    have z : ∀ l : List Nat, (l.map (fun _=>0)).sum=0 := by
      intro l
      induction l with
      | nil => rfl
      | cons a t ih => simp [ih]
    rw [e,z]

theorem diagonalSum_step (k p q : Nat) (h : k<p+1+(q+1)) :
    diagonalSum k (p+1) (q+1)=diagonalSum k p (q+1)+diagonalSum k (p+1) q := by
  have left : diagonalSum k (p+1) (q+1) =
      diagonalSum k p (q+1) + singleBlock k (p+1) q := by
    simp only [diagonalSum]
    rw [List.range_succ,List.map_append,List.sum_append]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc]
  rw [left]
  have e : singleBlock k (p+1) q=diagonalSum k (p+1) q := by
    cases q with
    | zero =>
      rw [singleBlock,ite_eq_right (show ¬p+2≤k by omega)]
      rfl
    | succ q =>
      rw [singleBlock,ite_eq_right (show ¬p+2+(q+1)≤k by omega)]
      rfl
  rw [e]

theorem diagonalSum_eq_boundary (k p q : Nat) : diagonalSum k p q=boundary k p q := by
  cases p with
  | zero => rw [diagonalSum_zero]; simp [boundary]
  | succ p =>
    cases q with
    | zero => simp [boundary,diagonalSum]
    | succ q =>
      by_cases h : p+1+(q+1)≤k
      · rw [diagonalSum_below k _ _ h,boundary_below_seed k _ _ h]
      · rw [diagonalSum_step k _ _ (by omega),boundary,ite_eq_right (show ¬p+1+q+1≤k by omega),
          diagonalSum_eq_boundary k p (q+1),diagonalSum_eq_boundary k (p+1) q]
termination_by p+q
decreasing_by all_goals omega

theorem diagonalSum_symmetric (k p q : Nat) : diagonalSum k p q=diagonalSum k q p := by
  rw [diagonalSum_eq_boundary,diagonalSum_eq_boundary,boundary_symm]

end VincularFrontier
