import ActiveCompositions

namespace VincularFrontier

/-- Every cut is recorded by the number of retained records before it and the
entire (reblocked) suffix after it. The right end has an empty suffix. -/
def retainedCutsAux (i : Nat) : List Nat → List (Nat × List Nat)
  | [] => [(i,[])]
  | b::bs => (List.range b |>.map fun d => (i+d,(b-d)::bs)) ++
              retainedCutsAux (i+1) bs

def retainedCuts (b : List Nat) := retainedCutsAux 0 b

theorem shiftedChildren (i : Nat) (b : List Nat) :
    compositionChildrenAux (i+1) b =
      (retainedCutsAux i b).map (fun (r,s)=> (r+1)::s) := by
  induction b generalizing i with
  | nil => rfl
  | cons a t ih =>
    simp only [compositionChildrenAux,retainedCutsAux,List.map_append,List.map_map]
    rw [ih (i+1)]
    congr 1
    apply List.map_congr_left
    intro d _
    change (i+1+d)::(a-d)::t = (i+d+1)::(a-d)::t
    rw [show i+1+d=i+d+1 by omega]

def jointCuts (t : Nat) (B : List (List Nat)) : List (Nat × Nat) :=
  B.flatMap (fun b => ((retainedCuts b).filter (fun p=>decide (t≤p.2.sum))).map
    (fun (q,s)=>(q,prefMax s (s.sum-t))))

def jointAfter (t : Nat) (B : List (List Nat)) : List (Nat × Nat) :=
  (B.filter (eligible t)).map (fun b=>(b.headD 0,prefMax b (b.sum-t)))

theorem flatMap_congr_on {A B : Type} (L : List A) (f g : A→List B)
    (h : ∀ a∈L,f a=g a) : L.flatMap f=L.flatMap g := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons]
    rw [h a (by simp),ih (fun x hx=>h x (by simp [hx]))]

theorem cut_successor_joint (t : Nat) (B : List (List Nat)) :
    jointAfter t (B.flatMap compositionChildren) =
      (jointCuts t B).map (fun (p,q)=>(p+1,q+1)) := by
  unfold jointAfter jointCuts
  rw [List.filter_flatMap,List.map_flatMap,List.map_flatMap]
  apply flatMap_congr_on
  intro b _
  rw [compositionChildren,shiftedChildren 0 b,List.filter_map,List.map_map,List.map_map]
  have h : (eligible t) ∘ (fun p : Nat × List Nat => (p.1+1)::p.2)
      = (fun p=>decide (t≤p.2.sum)) := by
    funext p
    rcases p with ⟨q,s⟩
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply,eligible,decide_eq_true_eq]
    change t≤q+1+s.sum-(q+1) ↔ t≤s.sum
    omega
  change List.map _ (List.filter ((eligible t) ∘ (fun p : Nat × List Nat => (p.1+1)::p.2)) (retainedCutsAux 0 b)) = _
  rw [h]
  apply List.map_congr_left
  intro x hx
  rcases x with ⟨q,s⟩
  have ht : t≤s.sum := of_decide_eq_true (List.mem_filter.mp hx).2
  change (q+1,prefMax ((q+1)::s) (((q+1)::s).sum-t)) =
    (q+1,prefMax s (s.sum-t)+1)
  change (q+1,if q+1≤q+1+s.sum-t then 1+prefMax s (q+1+s.sum-t-(q+1)) else q+1+s.sum-t)=_
  have h1 : q+1≤q+1+s.sum-t := by omega
  rw [ite_eq_left h1]
  have e1 : q+1+s.sum-t-(q+1)=s.sum-t := by omega
  rw [e1, Nat.add_comm 1 (prefMax s (s.sum-t))]

theorem marginal_agreement_of_swapped
    (P : List (Nat × Nat)) (p : P.Perm (P.map Prod.swap)) :
    (P.map Prod.fst).Perm (P.map Prod.snd) := by
  have h := p.map Prod.fst
  simpa only [List.map_map,Function.comp_def,Prod.swap] using h

theorem joint_after_symmetric_of_cuts (t : Nat) (B : List (List Nat))
    (H : (jointCuts t B).Perm ((jointCuts t B).map Prod.swap)) :
    (jointAfter t (B.flatMap compositionChildren)).Perm
      ((jointAfter t (B.flatMap compositionChildren)).map Prod.swap) := by
  rw [cut_successor_joint]
  have q := H.map (fun (p,q)=> (p+1,q+1))
  simp only [List.map_map,Function.comp_def] at q ⊢
  exact q

def smallJointMatrix (n t bins : Nat) : List Nat :=
  let P := jointAfter t (compositions n)
  (List.range (bins*bins)).map (fun k => (P.filter (· == (k/bins,k%bins))).length)

set_option maxHeartbeats 10000000
set_option maxRecDepth 100000
theorem small_joint_symmetric :
    ∀ n : Fin 5, ∀ t : Fin 5, ∀ x : Fin 5, ∀ y : Fin 5,
      ((jointAfter t.val (compositions n.val)).filter (· == (x.val,y.val))).length =
      ((jointAfter t.val (compositions n.val)).filter (· == (y.val,x.val))).length := by decide


def truncatePrefix : List Nat → Nat → List Nat
  | [],_ => []
  | a::b,k => if a≤k then a::truncatePrefix b (k-a) else List.replicate k 1

def cutMatrix (t : Nat) (B : List (List Nat)) : List (Nat × Nat) :=
  (B.filter (fun b=>decide (t≤b.sum))).flatMap (fun b =>
    let c := truncatePrefix b (b.sum-t)
    (retainedCuts c).map (fun (l,s)=>(l,s.length)))

def stuckSeed : List (List Nat) := [[2,1,2],[1,2,1,1],[1,1,2,1]]

theorem test_seed_symmetry :
    ∀ t : Fin 6, ∀ i : Fin 8, ∀ j : Fin 8,
      ((cutMatrix t.val stuckSeed).filter (·==(i.val,j.val))).length =
      ((cutMatrix t.val stuckSeed).filter (·==(j.val,i.val))).length := by decide

theorem obstruction_to_arbitrary_state_induction :
    let next := stuckSeed.flatMap compositionChildren
    ((cutMatrix 0 next).filter (·==(2,3))).length =
      ((cutMatrix 0 next).filter (·==(3,2))).length+1 := by decide

end VincularFrontier
