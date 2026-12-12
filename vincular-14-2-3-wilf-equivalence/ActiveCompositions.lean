import Frontier

namespace VincularFrontier

def compositionChildrenAux (i : Nat) : List Nat → List (List Nat)
  | [] => [[i]]
  | b::bs => (List.range b |>.map fun d => (i+d)::(b-d)::bs) ++
                compositionChildrenAux (i+1) bs

def compositionChildren (b : List Nat) : List (List Nat) := compositionChildrenAux 1 b

def compositions : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (compositions n).flatMap compositionChildren

def prefMax (b : List Nat) (k : Nat) : Nat :=
  match b with
  | [] => 0
  | c::cs => if c≤k then 1+prefMax cs (k-c) else k

def eligible (tail : Nat) (b : List Nat) : Bool := decide (tail ≤ b.sum-(b.headD 0))

def histogram (n t bins : Nat) (usePrefix : Bool) : List Nat :=
  let mapped := (((compositions n).filter (eligible t)).map fun b =>
    if usePrefix then prefMax b (b.sum-t) else (b.headD 0))
  (List.range bins).map fun k => (mapped.filter (· == k)).length

set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

theorem initial_growth :
    (List.range 8).map (fun n => (compositions n).length) =
    [1,1,2,6,23,104,530,2958] := by decide

theorem checked_cuts :
    ∀ n : Fin 7, ∀ t : Fin 7,
    histogram n.val t.val 7 false = histogram n.val t.val 7 true := by decide

end VincularFrontier
