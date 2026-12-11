import AWGNEighthPairSingletonOwnerMaps

namespace AwgnCompletion

theorem eighth_pair_singleton_label_injective {m : Nat} (A B : Fin 2→CentroidBlock m) (D : CentroidBlock m)
    (H : Function.Injective (exteriorSites A B D)) :
    Function.Injective (pairSingletonJoin A (Fin.cases D B)) := by
  let V : Fin 5→Fin 5 := Fin.cases (exteriorSiteA 0)
    (Fin.cases (exteriorSiteA 1) (Fin.cases exteriorSiteD exteriorSiteB))
  have E : ∀ i,exteriorSites A B D (V i)=pairSingletonJoin A (Fin.cases D B) i :=
    Fin.cases (exteriorSites_A _ _ _ 0) (fun i=>Fin.cases (exteriorSites_A _ _ _ 1)
      (fun j=>Fin.cases (exteriorSites_D _ _ _) (fun k=>exteriorSites_B _ _ _ k) j) i)
  let V' : Fin 5→Fin 5 := Fin.cases 0
    (Fin.cases 1 (Fin.cases 3 (Fin.cases 4 (fun _ : Fin 1=>2))))
  have VI : ∀ i,V' (V i)=i := by decide
  intro i j h
  have Q : V i=V j := H ((E i).trans (h.trans (E j).symm))
  have R := congrArg V' Q
  simpa only [VI] using R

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
