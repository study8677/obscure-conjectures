import Std

namespace PentagonAffine

def vec (a b c d e : Fin 5) : List Nat :=
  [a.val,b.val,c.val,d.val,e.val]

def phase (neg : Bool) (vs : List Nat) : List Nat :=
  (List.range 5).zipWith (fun k v => ((if neg then 5-v else v)+2*k)%5) vs

def affine (a b : Fin 5) : List Nat := (List.range 5).map fun k => (a.val+b.val*k)%5

/- Both signed phase lists are permutations exactly for the fifteen
affine functions of slope 0, 1, or -1. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem classification :
    ∀ a b c d e : Fin 5,
      ((phase false (vec a b c d e)).Nodup ∧ (phase true (vec a b c d e)).Nodup) ↔
      (vec a b c d e = affine a 0 ∨ vec a b c d e = affine a 1 ∨ vec a b c d e = affine a 4) := by
  decide

end PentagonAffine
