import PairSums

namespace A238822Even

def exceptionalTag (i : Fin 30) : Bool := [5,6,12,18,24,25].contains i.val

theorem exceptional_conjugate :
    ∀ i : Fin 30, exceptionalTag (-i)=exceptionalTag i := by decide

theorem exceptional_not_opposite :
    ∀ i : Fin 30, exceptionalTag i=true → exceptionalTag (i+15)=false := by decide

theorem exceptional_not_three_orbit :
    ∀ i : Fin 30,
      ¬ (exceptionalTag i=true ∧ exceptionalTag (i+10)=true ∧ exceptionalTag (i+20)=true) := by decide

theorem exceptional_stabilizer :
    ∀ h : Fin 30, (∀ i : Fin 30, exceptionalTag (i+h)=exceptionalTag i) → h=0 := by decide

def permutations (a b c : Nat) : List Triple :=
  [(a,b,c),(a,c,b),(b,a,c),(b,c,a),(c,a,b),(c,b,a)]

def exceptionalRadii (k : Nat) : List Triple :=
  permutations (10*k) (12*k) (24*k) ++ permutations (20*k) (18*k) (6*k)

theorem exceptional_length (k : Nat) :
    (exceptionalRadii k).length=12 := rfl

theorem exceptional_nodup {k : Nat} (hk : 0<k) : (exceptionalRadii k).Nodup := by
  let scale : Triple → Triple := fun a => (a.1*k,a.2.1*k,a.2.2*k)
  have e : exceptionalRadii k=(exceptionalRadii 1).map scale := rfl
  rw [e]
  change List.Pairwise (fun a b => a≠b) ((exceptionalRadii 1).map scale)
  apply List.pairwise_map.mpr
  have h : (exceptionalRadii 1).Nodup := by decide
  apply h.imp
  intro a b ne eq
  apply ne
  exact Prod.ext (Nat.mul_right_cancel hk (congrArg Prod.fst eq))
    (Prod.ext (Nat.mul_right_cancel hk (congrArg (fun x : Triple => x.2.1) eq))
      (Nat.mul_right_cancel hk (congrArg (fun x : Triple => x.2.2) eq)))

theorem exceptional_proper {k : Nat} (hk : 0<k) {r : Triple} (hr : r∈exceptionalRadii k) :
    Proper (10*k) r ∧ PairBounds (10*k) r ∧ SameParity r := by
  simp only [exceptionalRadii,permutations,List.cons_append,List.nil_append,List.mem_cons,
    List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [Proper,PairBounds,SameParity] <;> omega

end A238822Even

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "custom axiom"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a}"
      count := count + 1
  logInfo m!"audited {count} local declarations"
