import AWGNNestedFiveRawPhysicalEndpoint

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum)
open AwgnFieldToolkit (le_of_lt mul_nonneg)

set_option maxHeartbeats 2900000 in
theorem nested_final_five_reference_bounds
    (Θ β Θ' β' : Nat→Fin 2→R) (μ μ' r : Nat→R) (θ : Nat→Fin 5→R)
    (Θp : ∀ t i,0<Θ t i) (βp : ∀ t i,0<β t i) (μp : ∀ t,0<μ t) (rp : ∀ t,0<r t)
    (A : ∀ t i,Θ t i≤2*Θ' t i ∧ Θ' t i≤2*Θ t i)
    (D : ∀ t,μ t≤2*μ' t ∧ μ' t≤2*μ t)
    (B : ∀ t i,r t*β t i≤2*β' t i ∧ β' t i≤2*(r t*β t i))
    (box : ∀ t,1+r t≤2*finSum (exteriorSites (Θ' t) (β' t) (μ' t)) ∧
      finSum (exteriorSites (Θ' t) (β' t) (μ' t))≤2*(1+r t))
    (defn : ∀ t i,θ t i=exteriorSites (Θ' t) (β' t) (μ' t) i/finSum (exteriorSites (Θ' t) (β' t) (μ' t))) :
    let u := fun t=>exteriorSites (Θ t) (fun i=>r t*β t i) (μ t)
    ∀ t i,0<u t i ∧ (1/4:R)*(1/(1+r t))*u t i≤θ t i ∧ θ t i≤4*(1/(1+r t))*u t i := by
  intro u t i
  let v := exteriorSites (Θ' t) (β' t) (μ' t)
  let m := finSum v
  have m1 : 0<1+r t := by have P:=rp t;grind only
  have mp : 0<m := by have P:=(box t).1;change 1+r t≤2*m at P;grind only
  have X (i : Fin 5) : 0<u t i ∧ u t i≤2*v i ∧ v i≤2*u t i := by
    refine exterior_sites_cases (fun i=>0<u t i ∧ u t i≤2*v i ∧ v i≤2*u t i) ?_ ?_ ?_ i
    · intro i;simpa only [u,v,exteriorSites_A] using And.intro (Θp t i) (A t i)
    · intro i
      simpa only [u,v,exteriorSites_B] using And.intro (AwgnFieldToolkit.mul_pos (rp t) (βp t i)) (B t i)
    · simpa only [u,v,exteriorSites_D] using And.intro (μp t) (D t)
  refine ⟨(X i).1,?_⟩
  rw [defn]
  exact nested_final_mass_normalization_bounds (u t i) (v i) (1+r t) m (X i).1 m1 mp (X i).2 (box t)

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
