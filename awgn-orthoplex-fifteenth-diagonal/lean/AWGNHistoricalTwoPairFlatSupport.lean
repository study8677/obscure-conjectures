import AWGNManyCenteredGroupsFlatRates

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)

def historicalTwoPairSize (a : Nat) : Fin 3→Nat := Fin.cases a (fun _ : Fin 2=>2)

def historicalTwoPairIndex (a : Nat) : (k : Fin 3)→Fin (historicalTwoPairSize a k)→Fin ((a+2)+2) :=
  Fin.cases (motive:=fun k=>Fin (historicalTwoPairSize a k)→Fin ((a+2)+2))
    (fun i=>Fin.castAdd 2 (Fin.castAdd 2 i))
    (Fin.cases (fun i : Fin 2=>Fin.castAdd 2 (Fin.natAdd a i)) (fun (_ : Fin 1) (i : Fin 2)=>Fin.natAdd (a+2) i))

def historicalTwoPairBlock (a : Nat) : Fin ((a+2)+2)→Fin 3 :=
  entryJoin3 (fun _ : Fin a=>0) (fun _ : Fin 2=>1) (fun _ : Fin 2=>2)

def historicalTwoPairSlot (a : Nat) (i : Fin ((a+2)+2)) : Fin (historicalTwoPairSize a (historicalTwoPairBlock a i)) := by
  unfold historicalTwoPairBlock
  refine Fin.addCases (motive:=fun i=>Fin (historicalTwoPairSize a (entryJoin3 (fun _ : Fin a=>0) (fun _ : Fin 2=>1) (fun _ : Fin 2=>2) i))) ?_ ?_ i
  · intro i
    refine Fin.addCases (motive:=fun i=>Fin (historicalTwoPairSize a (entryJoin3 (fun _ : Fin a=>0) (fun _ : Fin 2=>1) (fun _ : Fin 2=>2) (Fin.castAdd 2 i)))) ?_ ?_ i
    · intro i
      rw [entryJoin3_left]
      exact i
    · intro i
      rw [entryJoin3_middle]
      exact i
  · intro i
    rw [entryJoin3_right]
    exact i

private theorem fin3_list (k : Fin 3) : k=0 ∨ k=1 ∨ k=2 := by
  by_cases e : k.val=0
  · exact Or.inl (Fin.ext e)
  · by_cases q : k.val=1
    · exact Or.inr (Or.inl (Fin.ext q))
    · exact Or.inr (Or.inr (Fin.ext (by have h:=k.isLt;change k.val=2;omega)))

@[simp] theorem historicalTwoPairBlock_index (a : Nat) (k : Fin 3) (j : Fin (historicalTwoPairSize a k)) :
    historicalTwoPairBlock a (historicalTwoPairIndex a k j)=k := by
  rcases fin3_list k with rfl|rfl|rfl
  · exact entryJoin3_left _ _ _ j
  · exact entryJoin3_middle _ _ _ j
  · exact entryJoin3_right _ _ _ j

theorem historicalTwoPairIndex_inj (a : Nat) (k : Fin 3) : Function.Injective (historicalTwoPairIndex a k) := by
  intro i j h
  apply Fin.ext
  have q := congrArg (fun u : Fin ((a+2)+2)=>u.val) h
  rcases fin3_list k with rfl|rfl|rfl
  · exact q
  · change a+i.val=a+j.val at q
    omega
  · change a+2+i.val=a+2+j.val at q
    omega

theorem historicalTwoPairIndex_cover (a : Nat) (i : Fin ((a+2)+2)) :
    ∃ k j,historicalTwoPairIndex a k j=i := by
  refine Fin.addCases (motive:=fun i=>∃ k j,historicalTwoPairIndex a k j=i) ?_ ?_ i
  · intro i
    refine Fin.addCases (motive:=fun i=>∃ k j,historicalTwoPairIndex a k j=Fin.castAdd 2 i) ?_ ?_ i
    · exact fun j=>⟨0,j,rfl⟩
    · exact fun j=>⟨1,j,rfl⟩
  · exact fun j=>⟨2,j,rfl⟩

theorem historicalTwoPairIndex_disjoint (a : Nat) (k l : Fin 3) (ne : k≠l)
    (i : Fin (historicalTwoPairSize a k)) (j : Fin (historicalTwoPairSize a l)) :
    historicalTwoPairIndex a k i≠historicalTwoPairIndex a l j := by
  intro eq
  exact ne (by simpa only [historicalTwoPairBlock_index] using congrArg (historicalTwoPairBlock a) eq)

theorem historical_two_pair_coordinates_partition {a d : Nat}
    (X : Fin ((a+2)+2)→Fin d→R) (u : Fin a→R) (v w : Fin 2→R) (j : Fin d) :
    coordinates X (entryJoin3 u v w) j =
      coordinates (fun i=>X (historicalTwoPairIndex a 0 i)) u j+
      coordinates (fun i=>X (historicalTwoPairIndex a 1 i)) v j+
      coordinates (fun i=>X (historicalTwoPairIndex a 2 i)) w j := by
  unfold coordinates
  rw [AwgnFieldProjection.finSum_partition (m:=a+2) (k:=2),
    AwgnFieldProjection.finSum_partition (m:=a) (k:=2)]
  simp only [entryJoin3_left,entryJoin3_middle,entryJoin3_right]
  rfl

theorem historical_two_pair_mask_first {a d : Nat} (X : Fin ((a+2)+2)→Fin d→R)
    (u : Fin a→R) (j : Fin d) :
    coordinates X (entryJoin3 u (fun _ : Fin 2=>0) (fun _ : Fin 2=>0)) j=
      coordinates (fun i=>X (historicalTwoPairIndex a 0 i)) u j := by
  rw [historical_two_pair_coordinates_partition]
  simp only [coordinates,AwgnFieldToolkit.zero_mul,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero]

theorem historical_two_pair_mask_middle {a d : Nat} (X : Fin ((a+2)+2)→Fin d→R)
    (u : Fin 2→R) (j : Fin d) :
    coordinates X (entryJoin3 (fun _ : Fin a=>0) u (fun _ : Fin 2=>0)) j=
      coordinates (fun i=>X (historicalTwoPairIndex a 1 i)) u j := by
  rw [historical_two_pair_coordinates_partition]
  simp only [coordinates,AwgnFieldToolkit.zero_mul,AwgnFieldProjection.finSum_zero,
    AwgnFieldToolkit.zero_add,AwgnFieldToolkit.add_zero]

theorem historical_two_pair_mask_last {a d : Nat} (X : Fin ((a+2)+2)→Fin d→R)
    (u : Fin 2→R) (j : Fin d) :
    coordinates X (entryJoin3 (fun _ : Fin a=>0) (fun _ : Fin 2=>0) u) j=
      coordinates (fun i=>X (historicalTwoPairIndex a 2 i)) u j := by
  rw [historical_two_pair_coordinates_partition]
  simp only [coordinates,AwgnFieldToolkit.zero_mul,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.zero_add]

theorem historical_two_pair_mask {a d : Nat} (X : Fin ((a+2)+2)→Fin d→R)
    (u : Fin a→R) (v w : Fin 2→R) (k : Fin 3) (j : Fin d) :
    coordinates X (fun i=>if historicalTwoPairBlock a i=k then entryJoin3 u v w i else 0) j =
      coordinates (fun i=>X (historicalTwoPairIndex a k i))
        (Fin.cases (motive:=fun k=>Fin (historicalTwoPairSize a k)→R) u (Fin.cases v (fun _ : Fin 1=>w)) k) j := by
  classical
  have z : (fun i=>if historicalTwoPairBlock a i=k then entryJoin3 u v w i else 0)=
      entryJoin3 (fun i=>if (0:Fin 3)=k then u i else 0)
        (fun i=>if (1:Fin 3)=k then v i else 0) (fun i=>if (2:Fin 3)=k then w i else 0) := by
    funext i
    let left := fun i=>if historicalTwoPairBlock a i=k then entryJoin3 u v w i else 0
    let right := entryJoin3 (fun i=>if (0:Fin 3)=k then u i else 0)
        (fun i=>if (1:Fin 3)=k then v i else 0) (fun i=>if (2:Fin 3)=k then w i else 0)
    change left i=right i
    refine Fin.addCases (motive:=fun i=>left i=right i) ?_ ?_ i
    · intro i
      refine Fin.addCases (motive:=fun i=>left (Fin.castAdd 2 i)=right (Fin.castAdd 2 i)) ?_ ?_ i
      · intro i; simp only [left,right,historicalTwoPairBlock,entryJoin3_left]
      · intro i; simp only [left,right,historicalTwoPairBlock,entryJoin3_middle]
    · intro i; simp only [left,right,historicalTwoPairBlock,entryJoin3_right]
  rw [z]
  rcases fin3_list k with rfl|rfl|rfl
  · change coordinates X (entryJoin3 (fun i=>if (0:Fin 3)=0 then u i else 0)
        (fun i=>if (1:Fin 3)=0 then v i else 0) (fun i=>if (2:Fin 3)=0 then w i else 0)) j=
        coordinates (fun i=>X (historicalTwoPairIndex a 0 i)) u j
    simpa only [ite_true,show (1:Fin 3)≠0 by decide,show (2:Fin 3)≠0 by decide,ite_false] using
      historical_two_pair_mask_first X u j
  · change coordinates X (entryJoin3 (fun i=>if (0:Fin 3)=1 then u i else 0)
        (fun i=>if (1:Fin 3)=1 then v i else 0) (fun i=>if (2:Fin 3)=1 then w i else 0)) j=
        coordinates (fun i=>X (historicalTwoPairIndex a 1 i)) v j
    simpa only [show (0:Fin 3)≠1 by decide,show (2:Fin 3)≠1 by decide,ite_true,ite_false] using historical_two_pair_mask_middle X v j
  · change coordinates X (entryJoin3 (fun i=>if (0:Fin 3)=2 then u i else 0)
        (fun i=>if (1:Fin 3)=2 then v i else 0) (fun i=>if (2:Fin 3)=2 then w i else 0)) j=
        coordinates (fun i=>X (historicalTwoPairIndex a 2 i)) w j
    simpa only [show (0:Fin 3)≠2 by decide,show (1:Fin 3)≠2 by decide,ite_true,ite_false] using historical_two_pair_mask_last X w j

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
