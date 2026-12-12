import AWGNManyCenteredGroupsFlatRates

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)

def genericTripleSize (a b c : Nat) : Fin 3→Nat := Fin.cases a (Fin.cases b (fun _ : Fin 1=>c))

def genericTripleIndex (a b c : Nat) : (k : Fin 3)→Fin (genericTripleSize a b c k)→Fin ((a+b)+c) :=
  Fin.cases (motive:=fun k=>Fin (genericTripleSize a b c k)→Fin ((a+b)+c))
    (fun i=>Fin.castAdd c (Fin.castAdd b i))
    (Fin.cases (fun i : Fin b=>Fin.castAdd c (Fin.natAdd a i)) (fun (_ : Fin 1) (i : Fin c)=>Fin.natAdd (a+b) i))

def genericTripleBlock (a b c : Nat) : Fin ((a+b)+c)→Fin 3 :=
  entryJoin3 (fun _ : Fin a=>0) (fun _ : Fin b=>1) (fun _ : Fin c=>2)

private theorem fin3_list (k : Fin 3) : k=0 ∨ k=1 ∨ k=2 := by
  by_cases e : k.val=0
  · exact Or.inl (Fin.ext e)
  · by_cases q : k.val=1
    · exact Or.inr (Or.inl (Fin.ext q))
    · exact Or.inr (Or.inr (Fin.ext (by have h:=k.isLt;change k.val=2;omega)))

@[simp] theorem genericTripleBlock_index (a b c : Nat) (k : Fin 3) (j : Fin (genericTripleSize a b c k)) :
    genericTripleBlock a b c (genericTripleIndex a b c k j)=k := by
  rcases fin3_list k with rfl|rfl|rfl
  · exact entryJoin3_left _ _ _ j
  · exact entryJoin3_middle _ _ _ j
  · exact entryJoin3_right _ _ _ j

theorem genericTripleIndex_inj (a b c : Nat) (k : Fin 3) : Function.Injective (genericTripleIndex a b c k) := by
  intro i j h
  apply Fin.ext
  have q := congrArg (fun u : Fin ((a+b)+c)=>u.val) h
  rcases fin3_list k with rfl|rfl|rfl
  · exact q
  · change a+i.val=a+j.val at q
    omega
  · change a+b+i.val=a+b+j.val at q
    omega

theorem genericTripleIndex_cover (a b c : Nat) (i : Fin ((a+b)+c)) :
    ∃ k j,genericTripleIndex a b c k j=i := by
  refine Fin.addCases (motive:=fun i=>∃ k j,genericTripleIndex a b c k j=i) ?_ ?_ i
  · intro i
    refine Fin.addCases (motive:=fun i=>∃ k j,genericTripleIndex a b c k j=Fin.castAdd c i) ?_ ?_ i
    · exact fun j=>⟨0,j,rfl⟩
    · exact fun j=>⟨1,j,rfl⟩
  · exact fun j=>⟨2,j,rfl⟩

theorem genericTripleIndex_disjoint (a b c : Nat) (k l : Fin 3) (ne : k≠l)
    (i : Fin (genericTripleSize a b c k)) (j : Fin (genericTripleSize a b c l)) :
    genericTripleIndex a b c k i≠genericTripleIndex a b c l j := by
  intro eq
  exact ne (by simpa only [genericTripleBlock_index] using congrArg (genericTripleBlock a b c) eq)

theorem generic_triple_coordinates_partition {a b c d : Nat}
    (X : Fin ((a+b)+c)→Fin d→R) (u : Fin a→R) (v : Fin b→R) (w : Fin c→R) (j : Fin d) :
    coordinates X (entryJoin3 u v w) j =
      coordinates (fun i=>X (genericTripleIndex a b c 0 i)) u j+
      coordinates (fun i=>X (genericTripleIndex a b c 1 i)) v j+
      coordinates (fun i=>X (genericTripleIndex a b c 2 i)) w j := by
  unfold coordinates
  rw [AwgnFieldProjection.finSum_partition (m:=a+b) (k:=c),
    AwgnFieldProjection.finSum_partition (m:=a) (k:=b)]
  simp only [entryJoin3_left,entryJoin3_middle,entryJoin3_right]
  rfl


end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
