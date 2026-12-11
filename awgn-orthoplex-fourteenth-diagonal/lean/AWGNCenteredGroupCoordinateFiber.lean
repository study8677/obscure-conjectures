import AWGNFinitePositiveCircuitReindex

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates finSum)

theorem centered_coordinate_fiber {a b d m : Nat}
    (A : Fin a→Fin d→R) (r : Fin a→R)
    (owner : Fin a→Fin m) (k : Fin m)
    (ix : Fin b→Fin a) (ii : Function.Injective ix)
    (fiber : ∀ i,owner i=k ↔ ∃ l,ix l=i) (j : Fin d) :
    coordinates A (fun i=>if owner i=k then r i else 0) j =
      coordinates (fun l=>A (ix l)) (fun l=>r (ix l)) j := by
  classical
  let p (i : Fin a) (l : Fin b) : R := if i=ix l then r i*A i j else 0
  have one i : (if owner i=k then r i else 0)*A i j=finSum (p i) := by
    by_cases h : owner i=k
    · obtain ⟨l,lx⟩ := (fiber i).mp h
      have eq : (p i)=(fun u=>if u=l then r i*A i j else 0) := by
        funext u
        have E : (i=ix u)↔u=l := ⟨fun s=>ii (s.symm.trans lx.symm),fun s=>lx.symm.trans (congrArg ix s.symm)⟩
        simp only [p,E]
      simp only [h,ite_true,eq,AwgnFieldProjection.finSum_single]
    · have Q l : ¬(i=ix l) := fun s=>h ((fiber i).mpr ⟨l,s.symm⟩)
      simp only [h,ite_false,p,Q,AwgnFieldToolkit.zero_mul,
        AwgnFieldProjection.finSum_zero]
  have two l : finSum (fun i=>p i l)=r (ix l)*A (ix l) j := by
    simpa only [p] using
      (AwgnFieldProjection.finSum_single (fun i=>r i*A i j) (ix l))
  unfold coordinates
  exact (congrArg finSum (funext one)).trans
    ((AwgnFieldProjection.finSum_swap p).trans (congrArg finSum (funext two)))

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
