import CallanScore

namespace PoweredCatalan.CallanGrowth

mutual
  def Tree.unaryFirst : Tree → List Nat
  | .node _ .nil => []
  | .node x (.cons a .nil) => x :: a.unaryFirst
  | .node _ (.cons a (.cons _ _)) => a.unaryFirst
  def Forest.unaryFirst : Forest → List Nat
  | .nil => []
  | .cons a _ => a.unaryFirst
end

mutual
  theorem Tree.unaryFirst_shift (t : Tree) :
      t.shift.unaryFirst=t.unaryFirst.map Nat.succ := by
    cases t with
    | node x f =>
      cases f with
      | nil => rfl
      | cons a f =>
        cases f with
        | nil => simp [Tree.shift,Forest.shift,Tree.unaryFirst,Tree.unaryFirst_shift a]
        | cons b f => exact Tree.unaryFirst_shift a
  theorem Forest.unaryFirst_shift (f : Forest) :
      f.shift.unaryFirst=f.unaryFirst.map Nat.succ := by
    cases f with
    | nil => rfl
    | cons a f => exact Tree.unaryFirst_shift a
end

theorem addLeaf_unaryFirst (f : Forest) : (addLeaf f).unaryFirst=[] := rfl

theorem Forest.unaryFirst_app (a b : Forest) (ha : a≠.nil) :
    (a.app b).unaryFirst=a.unaryFirst := by
  cases a <;> simp_all [Forest.app,Forest.unaryFirst]

theorem Forest.unaryFirst_take (f : Forest) (c : Nat) (hc : 0<c) :
    (f.take c).unaryFirst=f.unaryFirst := by
  cases c with
  | zero => omega
  | succ c => cases f <;> rfl

theorem addInternal_unaryFirst (f : Forest) (i c : Nat) (hi : i+c≤f.len) (hc : 0<c) :
    (addInternal f i c).unaryFirst =
      if i=0 ∧ c=1 then 1 :: f.unaryFirst.map Nat.succ else f.unaryFirst.map Nat.succ := by
  let g:=f.shift
  let L:=g.take i
  let C:=(g.drop i).take c
  let R:=(g.drop i).drop c
  have hl : L.len=i := by
    have hx : i≤f.len := by omega
    simp [g,L,Nat.min_eq_left hx]
  have hC : C.len=c := by
    have hx : c≤f.len-i := by omega
    simp [C,g,Nat.min_eq_left hx]
  change (L.app (.cons (.node 1 C) R)).unaryFirst = _
  rw [← Forest.unaryFirst_shift]
  by_cases hz : i=0
  · have heq : (L.app (.cons (.node 1 C) R)).unaryFirst =
      (Tree.node 1 (g.take c)).unaryFirst := by simp [L,C,hz,Forest.take,Forest.drop,Forest.app,Forest.unaryFirst]
    rw [heq]
    simp only [hz,true_and]
    have hTake : (g.take c).len=c := by simpa [C,hz,Forest.drop] using hC
    have he := Forest.unaryFirst_take g c hc
    cases hcc : g.take c with
    | nil =>
      rw [hcc,Forest.len] at hTake; omega
    | cons a t =>
      rw [hcc] at hTake he
      change a.unaryFirst = g.unaryFirst at he
      cases t with
      | nil =>
        simp [Forest.len] at hTake
        simp [Tree.unaryFirst,hTake.symm,he,g]
      | cons b t =>
        have no : c≠1 := by simp [Forest.len] at hTake; omega
        simp [Tree.unaryFirst,no,he,g]
  · have hn : L≠.nil := by intro h; exact hz (hl.symm.trans ((Forest.len_eq_zero L).mpr h))
    rw [Forest.unaryFirst_app _ _ hn]
    simp only [hz,false_and,ite_false]
    exact Forest.unaryFirst_take g i (by omega)

end PoweredCatalan.CallanGrowth
