import PhaseDihedral

namespace A359009.OrbitCountRecovery
open Lean.Grind Std

abbrev Chord := Nat×Nat
abbrev ChordPair := Chord×Chord

def sorted (a b : Nat) : Chord := (min a b,max a b)
def shift (c : Chord) (k : Nat) : Chord := sorted ((c.1+k)%235) ((c.2+k)%235)

def reflect (c : Chord) : Chord :=
  sorted ((237-c.1)%235) ((237-c.2)%235)

def witness (b : Bool) (k : Nat) : ChordPair :=
  (shift (0,2) k,shift (if b then (18,140) else (97,219)) k)

def orbitList : List ChordPair :=
  (List.range 235).flatMap (fun j=>[witness false j,witness true j])

theorem reflection_labels :
    reflect (0,2)=(0,2)∧reflect (97,219)=(18,140) := by decide +kernel

theorem orbitList_length : orbitList.length=470 := by decide +kernel
theorem orbitList_nodup : orbitList.Nodup := by decide +kernel

def anchored (p : ChordPair) : Bool := p.1.1==0 || p.2.1==0

theorem anchored_cases :
    orbitList.filter anchored =
    [((0,2),(97,219)),((0,2),(18,140)),((16,18),(0,113)),((95,97),(0,113)),
      ((138,140),(0,122)),((217,219),(0,122)),((0,233),(95,217)),((0,233),(16,138))] := by
  decide +kernel

end A359009.OrbitCountRecovery
