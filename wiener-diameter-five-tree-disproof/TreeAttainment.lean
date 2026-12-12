import Statement

namespace WienerDiameter.TreeAttainment
open WienerDiameter

def right (x : V) : Bool := decide (x.val=1 ∨ 9≤x.val)
def isCenter (x : V) : Bool := decide (x.val≤1)
def branch (x : V) : V :=
  if x.val≤1 then x else if x.val≤4 then 2 else if x.val≤8 then 5
  else if x.val≤11 then 9 else 12

def h (x : V) : Nat :=
  if isCenter x then 0 else if branch x=x then 1 else 2

def parent (x : V) : V :=
  if isCenter x then 0 else if h x=1 then (if right x then 1 else 0) else branch x

def graph (x y : V) : Bool := decide (x≠y ∧ (parent x=y ∨ parent y=x))

def dist (x y : V) : Nat :=
  if x=y then 0 else
  if right x≠right y then h x+h y+1
  else if branch x=branch y then h x+h y-2
  else h x+h y

def subtree (r x : V) : Bool :=
  if r.val=1 then right x else if h r=1 then decide (branch x=r) else decide (x=r)

def cutSide (x y z : V) : Bool :=
  if parent y=x then subtree y z else !(subtree x z)

set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem simple : Simple graph := by refine ⟨?_,?_⟩ <;> decide +kernel

def lip (x y z : V) : Bool := decide (graph x y=true → dist x z≤dist y z+1)
def down (x y z : V) : Bool := graph x z && decide (dist z y+1=dist x y)

theorem exact : Exact graph dist := by
  apply exact_of_potentials
  · decide +kernel
  · intro x y z edge
    have test : (vertices.all (fun x=>vertices.all (fun y=>vertices.all (lip x y))))=true := by decide +kernel
    have X := (List.all_eq_true.mp test) x (in_vertices x)
    have Y := (List.all_eq_true.mp X) y (in_vertices y)
    have Z := (List.all_eq_true.mp Y) z (in_vertices z)
    exact (of_decide_eq_true Z) edge
  · intro x y diff
    have test : (vertices.all (fun x=>vertices.all (fun y=>decide (x=y) || vertices.any (down x y))))=true := by decide +kernel
    have X := (List.all_eq_true.mp test) x (in_vertices x)
    have Y := (List.all_eq_true.mp X) y (in_vertices y)
    rw [decide_eq_false diff,Bool.false_or] at Y
    obtain ⟨z,_,H⟩ := List.any_eq_true.mp Y
    have T := (Bool.and_eq_true _ _).mp H
    exact ⟨z,T.1,of_decide_eq_true T.2⟩

def edgeCut (x y u v : V) : Bool :=
  decide (graph u v=true → cutSide x y u=false → cutSide x y v=true → u=x ∧ v=y)
def validCut (x y : V) : Bool := if graph x y then
    decide (cutSide x y x=false ∧ cutSide x y y=true) &&
      vertices.all (fun u=>vertices.all (edgeCut x y u))
  else true

theorem tree : Tree graph := by
  refine ⟨fun x y=>⟨dist x y,exact.attains x y⟩,?_⟩
  intro x y ed
  have cert : (vertices.all (fun x=>vertices.all (validCut x)))=true := by decide +kernel
  have X := (List.all_eq_true.mp cert) x (in_vertices x)
  have Y := (List.all_eq_true.mp X) y (in_vertices y)
  unfold validCut at Y
  rw [ed] at Y
  have H := (Bool.and_eq_true _ _).mp Y
  have sides : cutSide x y x=false ∧ cutSide x y y=true := of_decide_eq_true H.1
  refine ⟨cutSide x y,⟨sides.1,sides.2,?_⟩⟩
  intro u v edge f t
  have P := (List.all_eq_true.mp H.2) u (in_vertices u)
  have Q := (List.all_eq_true.mp P) v (in_vertices v)
  exact (of_decide_eq_true Q) edge f t

theorem diameter : DiameterFive dist := by
  refine ⟨?_,⟨3,10,by decide⟩⟩
  decide +kernel

theorem optimum_tree_witness :
    ∃ A D,Simple A ∧ Exact A D ∧ Acyclic A ∧ DiameterFive D ∧ Wiener D=388 :=
  ⟨graph,dist,simple,exact,acyclic_from_tree graph simple tree,diameter,by decide +kernel⟩

end WienerDiameter.TreeAttainment
