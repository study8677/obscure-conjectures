import Ratios

namespace SignedTreeRatios

abbrev TreeCode := List Nat
abbrev ForestCode := List TreeCode

def codeLE : TreeCode → TreeCode → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x::xs, y::ys => if x=y then codeLE xs ys else x<y

def rootCode (a b : ForestCode) : TreeCode :=
  let la := a.flatten
  let lb := b.flatten
  if codeLE la lb then [1]++la++[2]++lb++[3] else [1]++lb++[2]++la++[3]

def insertCode (x : TreeCode) : ForestCode → ForestCode
  | [] => [x]
  | y::ys => if codeLE x y then x::y::ys else y::insertCode x ys

def canonicalForest : ForestCode → ForestCode
  | [] => []
  | x::xs => insertCode x (canonicalForest xs)

def unique [BEq α] : List α → List α
  | [] => []
  | x::xs => if xs.any (fun y => x == y) then unique xs else x::unique xs

def classes : Nat → Array (List TreeCode) × Array (List ForestCode)
  | 0 => (#[[]],#[[[]]])
  | n+1 =>
    let (ts,fs) := classes n
    let newTrees := unique ((List.range (n+1)).flatMap fun i =>
      (fs[i]?.getD []).flatMap fun a =>
        (fs[n-i]?.getD []).map (rootCode a))
    let allTrees := ts.push newTrees
    let newForests := unique ((List.range (n+1)).flatMap fun i =>
      ((allTrees[i+1]?.getD []).flatMap fun t =>
        (fs[n-i]?.getD []).map (fun f => canonicalForest (t::f))))
    (allTrees,fs.push newForests)

theorem structural_small_counts :
    (classes 4).1.toList.map List.length = [0,1,1,3,7] ∧
    (classes 4).2.toList.map List.length = [1,1,2,5,13] := by decide

theorem structural_nonmonotonic :
    ∃ n : Nat, 2 ≤ n ∧
      let t := (classes (n+1)).1
      (t[n+1]?.getD []).length * (t[n-1]?.getD []).length <
        ((t[n]?.getD []).length)^2 :=
  ⟨3,by decide,by decide⟩

end SignedTreeRatios
