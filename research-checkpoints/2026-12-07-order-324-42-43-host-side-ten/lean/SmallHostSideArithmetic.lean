import Init.Omega

namespace SmallHostSideArithmetic

def sides : List (Nat × Nat) :=
  (List.range 51).flatMap fun s => (List.range 51).map fun t => (s,t)

def upper (s t : Nat) : Nat := min 188 (min (s*t) (6*s+13*(t-6)))

def candidate (st : Nat × Nat) : Bool :=
  let (s,t) := st
  let v := s+t
  decide (11≤t ∧ t≤s ∧ 27≤v ∧ v≤50 ∧
    1080*s*t+45*v*(188-upper s t)≤7776*v)

set_option maxRecDepth 20000 in
theorem only_balanced_case : sides.filter candidate = [(14,14)] := by decide

theorem balanced_edge_lower (n : Int) (h : 1080*196+45*28*(188-n)≤7776*28) :
    184≤n := by omega

theorem deletion_contradiction (n : Int) (hn : 184≤n) :
    6 < 27-(196-n) := by omega

#print axioms sides
#print axioms upper
#print axioms candidate
#print axioms only_balanced_case
#print axioms balanced_edge_lower
#print axioms deletion_contradiction
end SmallHostSideArithmetic
