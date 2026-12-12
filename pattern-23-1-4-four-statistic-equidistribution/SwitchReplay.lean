import SwitchCommute
import FiberProduct

namespace PoweredCatalan.SwitchWords

abbrev States := List State

def sweep (tag : Option Nat) (x : States) : States := x.flatMap (interior tag)
def pivots (x : States) : States := x.flatMap pivot

inductive Event where
  | addLeaf
  | internal (mark : Option Nat)
  deriving DecidableEq

def eventUpdate (event : Event) (x y : States) : States × States :=
  match event with
  | .addLeaf => (x.map leaf,y.map leaf++pivots x)
  | .internal t => (sweep t x,sweep t y)

def replay (events : List Event) (x y : States) : States × States :=
  events.foldl (fun (a,b) event => eventUpdate event a b) (x,y)

theorem sweep_leaf_commutator (x : States) :
    (sweep none (x.map leaf)).Perm ((sweep none x).map leaf++pivots x) := by
  unfold sweep pivots
  rw [List.flatMap_map,List.map_flatMap]
  change (x.flatMap (fun s=>interior none (leaf s))).Perm
    ((x.flatMap (fun s=>(interior none s).map leaf))++x.flatMap pivot)
  have point := PoweredCatalan.FiberProduct.flatmap_congr
    (fun s=>interior none (leaf s)) (fun s=>(interior none s).map leaf++pivot s) x
    (fun s _=>interior_leaf s)
  exact point.trans (flatMap_distribute _ _ _)

theorem sweep_commute (t : Option Nat) (x : States) :
    (sweep none (sweep t x)).Perm (sweep t (sweep none x)) := by
  unfold sweep
  rw [List.flatMap_assoc,List.flatMap_assoc]
  exact PoweredCatalan.FiberProduct.flatmap_congr _ _ x (fun s _=>interior_commute t s)

theorem event_invariant (event : Event) (x y : States)
    (h : y.Perm (sweep none x)) :
    (eventUpdate event x y).2.Perm (sweep none (eventUpdate event x y).1) := by
  cases event with
  | addLeaf =>
    exact ((h.map leaf).append_right (pivots x)).trans (sweep_leaf_commutator x).symm
  | internal t =>
    exact (h.flatMap_right (interior t)).trans (sweep_commute t x).symm

theorem replay_invariant (word : List Event) (x y : States)
    (h : y.Perm (sweep none x)) :
    (replay word x y).2.Perm (sweep none (replay word x y).1) := by
  induction word generalizing x y with
  | nil => exact h
  | cons event word ih =>
    exact ih _ _ (event_invariant event x y h)

def base : State := ⟨0,0,[]⟩

theorem replay_initial (word : List Event) :
    (replay word [base] []).2.Perm (sweep none (replay word [base] []).1) := by
  apply replay_invariant
  rfl

end PoweredCatalan.SwitchWords
