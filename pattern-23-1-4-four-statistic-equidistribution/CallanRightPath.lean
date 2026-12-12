import CallanInverse

namespace PoweredCatalan.CallanGrowth
open PoweredCatalan.InversionGrowth

mutual
  def Tree.rpath : Tree → List Nat
  | .node _ .nil => []
  | .node x (.cons a t) => x :: (Forest.cons a t).rpath
  def Forest.rpath : Forest → List Nat
  | .nil => []
  | .cons a .nil => a.rpath
  | .cons _ (.cons a t) => (Forest.cons a t).rpath
end

@[simp] theorem Forest.len_eq_zero (f : Forest) : f.len=0 ↔ f=.nil := by
  cases f <;> simp [Forest.len]

@[simp] theorem Forest.app_nil_local (f : Forest) : f.app .nil=f := by
  cases f with
  | nil => rfl
  | cons a t => simp [Forest.app,Forest.app_nil_local t]
termination_by structural f

theorem Forest.rpath_app_nonempty (a b : Forest) (hb : b≠.nil) :
    (a.app b).rpath=b.rpath := by
  cases a with
  | nil => rfl
  | cons x t =>
    have hn : t.app b≠.nil := by
      have hl : b.len≠0 := fun e => hb ((Forest.len_eq_zero b).mp e)
      intro eq
      have ht : (t.app b).len=0 := (Forest.len_eq_zero _).mpr eq
      simp only [Forest.len_app] at ht
      omega
    have he : (Forest.cons x (t.app b)).rpath=(t.app b).rpath := by
      cases hh : t.app b with
      | nil => exact False.elim (hn hh)
      | cons a t => rfl
    exact he.trans (Forest.rpath_app_nonempty t b hb)
termination_by structural a

mutual
  theorem Tree.rpath_shift (t : Tree) : t.shift.rpath=t.rpath.map Nat.succ := by
    cases t with
    | node x f =>
      cases f with
      | nil => rfl
      | cons a t =>
        have hh := Forest.rpath_shift (.cons a t)
        simp only [Tree.shift,Forest.shift,Tree.rpath,List.map_cons]
        exact congrArg (List.cons (x+1)) hh
  theorem Forest.rpath_shift (t : Forest) : t.shift.rpath=t.rpath.map Nat.succ := by
    cases t with
    | nil => rfl
    | cons a f =>
      cases f with
      | nil => exact Tree.rpath_shift a
      | cons c w => exact Forest.rpath_shift (.cons c w)
end

theorem addLeaf_rpath (f : Forest) :
    (addLeaf f).rpath=f.rpath.map Nat.succ := by
  cases f with
  | nil => rfl
  | cons a w => exact Forest.rpath_shift (.cons a w)

theorem addInternal_rpath (f : Forest) (i c : Nat) (hv : i+c≤f.len) (hc : 0<c) :
    (addInternal f i c).rpath =
      if i+c=f.len then 1 :: f.rpath.map Nat.succ else f.rpath.map Nat.succ := by
  let g:=f.shift
  let L:=g.take i
  let S:=(g.drop i).take c
  let R:=(g.drop i).drop c
  have split : g=L.app (S.app R) := by dsimp [L,S,R]; rw [Forest.take_drop,Forest.take_drop]
  have slen : S.len=c := by
    have hl : c≤f.len-i := by omega
    simp [S,g,Nat.min_eq_left hl]
  have rlen : R.len=f.len-(i+c) := by simp [R,g]; omega
  have notS : S≠.nil := by intro h; rw [h,Forest.len] at slen; omega
  have u : (addInternal f i c)=L.app (.cons (.node 1 S) R) := rfl
  rw [u,Forest.rpath_app_nonempty _ _ (by intro h; cases h)]
  cases hR : R with
  | nil =>
    have he : i+c=f.len := by rw [hR,Forest.len] at rlen; omega
    have gr : g.rpath=S.rpath := by
      rw [split,hR,Forest.app_nil_local,Forest.rpath_app_nonempty _ _ notS]
    have rr : (Forest.cons (.node 1 S) .nil).rpath=1::S.rpath := by
      cases hs : S with
      | nil => exact False.elim (notS hs)
      | cons a t => rfl
    rw [ite_eq_left he,rr,← Forest.rpath_shift,gr]
  | cons a t =>
    have he : ¬i+c=f.len := by rw [hR,Forest.len] at rlen; omega
    have gr : g.rpath=R.rpath := by
      rw [split,←Forest.app_assoc,Forest.rpath_app_nonempty _ _ (by rw [hR]; intro h; cases h)]
    rw [ite_eq_right he,← Forest.rpath_shift,gr,hR]
    rfl

theorem history_rpath_iff {n k : Nat} (t : History n k) (x : Nat) :
    x ∈ (History.forest t).rpath ↔ 0<x ∧ x<n ∧ t.code x=x := by
  induction t generalizing x with
  | empty => simp [History.forest,Forest.rpath]
  | @leaf n k p ih =>
    simp only [History.forest, addLeaf_rpath]
    cases x with
    | zero => simp [List.mem_map]
    | succ x =>
      have hh := maximal_shift p.code (fun _ => false) x
      simp only [History.code] at *
      rw [hh]
      simp only [Bool.false_eq_true,and_false,or_false]
      constructor
      · intro hx
        obtain ⟨y,hy,hyx⟩ := List.mem_map.mp hx
        have eq : y=x := by omega
        subst y
        rcases (ih x).mp hy with ⟨ha,hb,hc⟩
        exact ⟨by omega,by omega,hc,ha⟩
      · rintro ⟨_,hb,hc,ha⟩
        exact List.mem_map.mpr ⟨x,(ih x).mpr ⟨ha,by omega,hc⟩,rfl⟩
  | @wrap n k p a b hab hb ih =>
    have nv : 0<n := by
      by_cases z : n=0
      · subst n; cases p; omega
      · omega
    have h0 : p.code 0=0 := by have h := p.bounded_code 0 nv; omega
    have hv : b-1-a+(k-b+1)≤(History.forest p).len := by
      rw [history_forest_degree p]; omega
    have hpos : 0<k-b+1 := by omega
    have eq : (b-1-a+(k-b+1)=(History.forest p).len) ↔ a=0 := by
      rw [history_forest_degree p]; omega
    rw [History.forest,addInternal_rpath _ _ _ hv hpos]
    simp only [eq]
    cases x with
    | zero => by_cases z : a=0 <;> simp [z,List.mem_map]
    | succ x =>
      rw [History.code,maximal_markFor n p.code a b x nv h0 hab (by rwa [p.degree_code])]
      have hset : x+1 ∈ (History.forest p).rpath.map Nat.succ ↔
          0<x ∧ x<n ∧ p.code x=x := by
        constructor
        · intro hx
          obtain ⟨y,hy,ey⟩ := List.mem_map.mp hx
          have ex : y=x := by omega
          subst y
          exact (ih x).mp hy
        · intro h
          exact List.mem_map.mpr ⟨x,(ih x).mpr h,rfl⟩
      by_cases z : a=0
      · simp only [z,ite_true,List.mem_cons,hset]
        constructor
        · rintro (h|⟨hx,hn,he⟩)
          · exact ⟨by omega,by omega,Or.inr ⟨by omega,trivial⟩⟩
          · exact ⟨by omega,by omega,Or.inl ⟨he,hx⟩⟩
        · rintro ⟨_,hh,h | h⟩ <;> omega
      · simp only [z,ite_false,hset, and_false,or_false]
        constructor <;> omega

end PoweredCatalan.CallanGrowth
