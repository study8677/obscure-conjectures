import GraphDistance

namespace WienerDiameter.Counterexample
open WienerDiameter

def depth (v : V) : Nat := if v.val=0 then 0 else (v.val-1)%5+1
def arm (v : V) : Nat := (v.val-1)/5
def delta (x y : Nat) : Nat := (x-y)+(y-x)

def graph (x y : V) : Bool :=
  if x.val=0 then decide (depth y=1)
  else if y.val=0 then decide (depth x=1)
  else if arm x=arm y then decide (delta (depth x) (depth y)=1)
  else decide (depth x=5 ∧ depth y=5)

def distances (x y : V) : Nat :=
  if x.val=0 then depth y
  else if y.val=0 then depth x
  else if arm x=arm y then delta (depth x) (depth y)
  else min (depth x+depth y) (11-depth x-depth y)

set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem graph_simple : Simple graph := by
  refine ⟨?_,?_⟩ <;> decide +kernel

theorem zero_dist : ∀ x y,distances x y=0 ↔ x=y := by decide +kernel

def lipRow (x y z : V) : Bool := decide (graph x y=true → distances x z≤distances y z+1)

theorem lipCheck : (vertices.all (fun x=>vertices.all (fun y=>vertices.all (lipRow x y))))=true := by
  decide +kernel
theorem graph_lip (x y z : V) (h : graph x y=true) : distances x z≤distances y z+1 := by
  have A := (List.all_eq_true.mp lipCheck) x (in_vertices x)
  have B := (List.all_eq_true.mp A) y (in_vertices y)
  have C := (List.all_eq_true.mp B) z (in_vertices z)
  exact (of_decide_eq_true C) h

def canStep (x y z : V) : Bool := graph x z && decide (distances z y+1=distances x y)

theorem stepCheck : (vertices.all (fun x=>vertices.all (fun y=>decide (x=y) || vertices.any (canStep x y))))=true := by
  decide +kernel
theorem graph_next (x y : V) (h : x≠y) : ∃ z,graph x z=true ∧ distances z y+1=distances x y := by
  have A := (List.all_eq_true.mp stepCheck) x (in_vertices x)
  have B := (List.all_eq_true.mp A) y (in_vertices y)
  rw [decide_eq_false h,Bool.false_or] at B
  obtain ⟨z,_,Hz⟩ := List.any_eq_true.mp B
  have R := (Bool.and_eq_true _ _).mp Hz
  exact ⟨z,R.1,of_decide_eq_true R.2⟩

theorem graph_exact : Exact graph distances :=
  exact_of_potentials graph distances zero_dist graph_lip graph_next

theorem diameter : DiameterFive distances := by
  refine ⟨?_,⟨0,5,by decide⟩⟩
  decide +kernel

theorem sum_exact : twiceWiener distances=780 := by decide +kernel

end WienerDiameter.Counterexample
