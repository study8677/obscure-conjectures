import AWGNFinitePositiveCircuitReindex

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates CoordinateIndependent)

theorem compact_prefix_full_circuit {a N d : Nat} (le : a+1≤N)
    (V : Fin N→Fin d→R) (I : Fin (a+1)→Fin N) (Ii : Function.Injective I)
    (pref : ∀ i,(I i).val<a+1)
    (w : Fin (a+1)→R) (wp : ∀ i,0<w i)
    (wz : coordinates (fun i=>V (I i)) w=(fun _=>0))
    (base : ∀ i,CoordinateIndependent (fun j=>V (I (omitFamilyIndex i j)))) :
    ∃ c : Fin (a+1)→R,(∀ i,0<c i) ∧
      coordinates (fun i=>V (Fin.castLE le i)) c=(fun _=>0) ∧
      CoordinateIndependent (fun j : Fin a=>V (Fin.castLE le j.succ)) := by
  let p (i : Fin (a+1)) : Fin (a+1) := ⟨(I i).val, pref i⟩
  have pi : Function.Injective p := fun _ _ e=>Ii (Fin.ext (congrArg (fun j : Fin (a+1)=>j.val) e))
  have S := fin_self_injection_surjective p pi
  let q := fun i=>Classical.choose (S i)
  have Q i : p (q i)=i := Classical.choose_spec (S i)
  have qi : Function.Injective q := fun i j e=>(Q i).symm.trans ((congrArg p e).trans (Q j))
  have eq i : I (q i)=Fin.castLE le i := by
    apply Fin.ext
    exact congrArg (fun j : Fin (a+1)=>j.val) (Q i)
  simpa only [eq] using positive_circuit_reindex (fun i=>V (I i)) w wp wz base q qi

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
