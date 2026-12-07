import Std

theorem integerSplit (n k : Nat) : n≤k ∨ k+1≤n := by omega
theorem activatedDegree (k d p t oneP oneT : Nat)
    (hp : d+oneP≤p) (ht : t≤d+oneT) (hd : d+k=36) :
    d≤p ∧ t≤d+oneT := by omega
theorem counts : (41 : Nat)-6=35 ∧ 47+6+57+6=116 := by decide

#print axioms integerSplit
#print axioms activatedDegree
#print axioms counts
