import Std

namespace VincularFrontier

def splitAfterChoice (l r : List Nat) (i : Nat) : List Nat × List Nat :=
  if i<l.length then
    let a := l.take i
    let b := (l.drop i).head!
    let c := l.drop (i+1)
    (a ++ (if b=1 then [] else [b-1]), c++r)
  else
    let j := i-l.length
    let k := (r.take (j+1)).sum-1
    (l++(if k=0 then [] else [k]),r.drop (j+1))

def completions : Nat → List Nat → List Nat → Nat
  | 0,l,r => if l.isEmpty && r.isEmpty then 1 else 0
  | n+1,l,r =>
      ((List.range (l.length+r.length)).map (fun i =>
        let (a,b) := splitAfterChoice l r i
        completions n a b)).sum

def countB : Nat → Nat
  | 0 => 1
  | m+1 =>
    ((List.range (m+1)).map fun i =>
       completions m (List.replicate i 1) (List.replicate (m-i) 1)).sum

abbrev Bucket := Nat × Nat × Nat

def appendActive (state : Bucket) : List Bucket :=
  let (m,r,count) := state
  ((List.range (r+1)).map (fun j => (m+1,j+1,count))) ++
  ((List.range (m-r)).map (fun i => (m-i,r+1,count)))

def activeStates : Nat → List Bucket
  | 0 => [(0,0,1)]
  | n+1 => (activeStates n).flatMap appendActive

def countA (n : Nat) : Nat := ((activeStates n).map (fun (_,_,n')=>n')).sum

set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

theorem initial_A : (List.range 8).map countA = [1,1,2,6,23,104,530,2958] := by decide
theorem initial_B : (List.range 8).map countB = [1,1,2,6,23,104,530,2958] := by decide

end VincularFrontier
