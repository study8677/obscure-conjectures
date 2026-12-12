import InductionInputs

namespace PoweredCatalan.CallanGrowth
open PoweredCatalan.RightRecords

def wrapForest (V : Forest) : Forest := .cons ((rooted V).relabel Nat.succ) .nil

theorem wrap_intrinsic (V : Forest) :
    intrinsic (wrapForest V)=intrinsic V+1 := by
  rw [intrinsic_nonempty _ (by intro e; cases e),wrapForest]
  simp only [Forest.score,Nat.add_zero]
  rw [←rooted_score]
  exact congrArg (·+1) (Tree.score_relabel _ Nat.succ none (fun a _ b _=>by omega))

theorem wrap_unary (V : Forest) :
    ((rooted (wrapForest V)).unaryFirst.map Nat.succ)=
      1 :: ((rooted V).unaryFirst.map Nat.succ).map Nat.succ := by
  rw [rooted_marks]
  have len : (wrapForest V).len=1 := rfl
  rw [ite_eq_left len]
  simp only [wrapForest,Forest.unaryFirst,Tree.unaryFirst_relabel,List.map_map]

theorem wrap_first_leaf (V : Forest) (ne : V≠.nil) :
    (wrapForest V).leaves.headD 0=V.leaves.headD 0+1 := by
  rw [wrapForest]
  simp only [Forest.leaves,List.append_nil,Tree.leaves_relabel]
  have no := Forest.leaves_nonempty_local V ne
  cases V with
  | nil => contradiction
  | cons a u =>
    change ((Forest.cons a u).leaves.map Nat.succ).headD 0=(Forest.cons a u).leaves.headD 0+1
    cases e : (Forest.cons a u).leaves with
    | nil => exact False.elim (no e)
    | cons b t => rfl

theorem empty_right_records (P : List Nat) (pos : ∀ x∈P,0<x) :
    marks (P.map Nat.succ++[1])=(marks P).map Nat.succ++[1] := by
  have pp : ∀ x∈P.map Nat.succ,1<x := fun x hx=>by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    have h := pos a ha
    omega
  rw [marks_last_minimum 1 _ pp,marks_relabel _ _ (fun x _ y _=>by omega)]


theorem empty_right_low_records (P : List Nat) (c : Nat) (pos : ∀ x∈P,0<x) :
    (marks (P.map Nat.succ++[1])).reverse.filter (fun x=>decide (x≤c+1)) =
      1 :: (((marks P).reverse.filter (fun x=>decide (x≤c))).map Nat.succ) := by
  rw [empty_right_records P pos,List.reverse_append,←List.map_reverse]
  simp only [List.reverse_singleton,List.singleton_append,List.filter_cons,
    show 1≤c+1 by omega,decide_true,ite_true,List.filter_map]
  congr 1

theorem attach_weak_marks_ordered (L R : List Nat) (n : Nat) (U V : Forest)
    (vu : IsCallan R.length U) (vv : IsCallan L.length V)
    (norm : R.Nodup) (pos : ∀ x∈R,1<x) (hr : R≠[]) :
    (marks (L++1::R)).reverse.filter
        (fun x=>decide (x≤(sourceAttach L n (upperForest R U) V).leaves.headD 0)) =
      (((marks (standard R)).reverse.filter (fun x=>decide (x<U.leaves.headD 0))).map
        (fun j=>valueAt R (j-1))) := by
  have h := congrArg List.reverse (attach_weak_marks L R n U V vu vv norm pos hr)
  simpa only [List.filter_reverse,List.map_reverse] using h

theorem strongAt_zero : StrongAt 0 := by
  apply List.Perm.refl

theorem weakAt_zero : WeakAt 0 := by
  apply List.Perm.refl

theorem strongAt_one : StrongAt 1 := by
  apply List.Perm.refl

theorem weakAt_one : WeakAt 1 := by
  apply List.Perm.refl


theorem perm_of_equal_key_fibers {A K : Type} [DecidableEq A] [DecidableEq K]
    (l r : List A) (key : A→K)
    (h : ∀ k, (l.filter (fun a=>decide (key a=k))).Perm
      (r.filter (fun a=>decide (key a=k)))) : l.Perm r := by
  apply List.perm_iff_count.mpr
  intro a
  have g := List.perm_iff_count.mp (h (key a)) a
  rw [List.count_filter (p:=fun x=>decide (key x=key a)) (by simp),
    List.count_filter (p:=fun x=>decide (key x=key a)) (by simp)] at g
  exact g

theorem weak_left_fiber (n : Nat) (hyp : WeakAt n) (F H : List Nat) (d : Nat)
    (bound : d≤F.headD 0) :
    ((forestFiber n (fun f=>(f.leaves,f.rpath)) (F,H)).map (fun f =>
      ((marks (lambda f)).filter (fun x=>decide (d<x))).length)).Perm
      ((forestFiber n (fun f=>(f.leaves,f.rpath)) (F,H)).map (fun f =>
        intrinsic f - (((rooted f).unaryFirst.map Nat.succ).filter (fun x=>decide (x≤d))).length)) := by
  let S := forestFiber n (fun f=>(f.leaves,f.rpath)) (F,H)
  let key := fun f : Forest=>(f.leaves,f.rpath)
  let wr := fun f : Forest=>((marks (lambda f)).length,(marks (lambda f)).reverse.filter (fun x=>decide (x≤f.leaves.headD 0)))
  let wf := fun f : Forest=>(intrinsic f,(rooted f).unaryFirst.map Nat.succ)
  have hP : ((allForests n).map (fun f=>(key f,wr f))).Perm
      ((allForests n).map (fun f=>(key f,wf f))) := by
    simpa only [List.map_map,weakRecord,weakForest,key,wr,wf,Function.comp_def]
      using hyp.map (fun a=>((a.1,a.2.1),a.2.2))
  have p := fiber_projection _ _ key key wr wf (F,H) hP
  have w := p.map (fun a : Nat × List Nat => a.1-(a.2.filter (fun x=>decide (x≤d))).length)
  simp only [List.map_map] at w
  change (S.map (_ ∘ (fun f=>((marks (lambda f)).length,(marks (lambda f)).reverse.filter (fun x=>decide (x≤f.leaves.headD 0)))))).Perm (S.map _) at w
  have e : (S.map ((fun a : Nat × List Nat=>a.1-(a.2.filter (fun x=>decide (x≤d))).length) ∘
      (fun f=>((marks (lambda f)).length,(marks (lambda f)).reverse.filter (fun x=>decide (x≤f.leaves.headD 0)))))) =
      (S.map (fun f=>((marks (lambda f)).filter (fun x=>decide (d<x))).length)) := by
    apply List.map_congr_left
    intro f hf
    have ef := Prod.mk.inj (of_decide_eq_true (List.mem_filter.mp hf).2)
    simp only [Function.comp_apply,List.filter_filter]
    have b : d≤f.leaves.headD 0 := by rwa [ef.1]
    have eq : ((marks (lambda f)).reverse.filter (fun x=>decide (x≤d)&&decide (x≤f.leaves.headD 0))) =
        ((marks (lambda f)).reverse.filter (fun x=>decide (x≤d))) := by
      apply List.filter_congr
      intro x hx
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      omega
    rw [eq,List.filter_reverse,List.length_reverse]
    have h := marked_trunc_complement (lambda f) d
    omega
  exact e ▸ w

end PoweredCatalan.CallanGrowth
