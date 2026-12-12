import AWGNPairSingletonGroupDomination
import AWGNMaskedVirtualOwnerReceiver

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates finSum)

def pairSingletonActive : Fin 5→Bool := Fin.cases true (Fin.cases true (Fin.cases true (fun _ : Fin 2=>false)))

theorem pair_singleton_fin_five_cases (T : Fin 5→Prop)
    (HA : ∀ i : Fin 2,T (Fin.cases 0 (fun _=>1) i))
    (HD : T 2) (HB : ∀ i : Fin 2,T i.succ.succ.succ) :
    ∀ i,T i := by
  intro i
  exact Fin.cases (HA 0) (fun j=>Fin.cases (HA 1) (fun k=>Fin.cases HD HB k) j) i

theorem pair_singleton_head_mass (a : Fin 2→R) (b : Fin 3→R) :
    finSum (fun i=>if pairSingletonActive i then pairSingletonJoin a b i else 0)=finSum a+b 0 := by
  simp only [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size]
  change a 0+(a 1+(b 0+(0+(0+0))))=a 0+(a 1+0)+b 0
  grind only

theorem pair_singleton_head_coordinates {d : Nat}
    (A : Fin 2→Fin d→R) (B : Fin 3→Fin d→R) (a : Fin 2→R) (b : Fin 3→R) :
    coordinates (maskOwnerSource pairSingletonActive (pairSingletonJoin A B)) (pairSingletonJoin a b)=
      (fun j=>coordinates A a j+b 0*B 0 j) := by
  funext j
  unfold coordinates
  simp only [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size]
  change a 0*A 0 j+(a 1*A 1 j+(b 0*B 0 j+(b 1*0+(b 2*0+0))))=a 0*A 0 j+(a 1*A 1 j+0)+b 0*B 0 j
  grind only

theorem pair_singleton_new_labels_range {m : Nat} (A B : Fin 2→CentroidBlock m) (D : CentroidBlock m)
    (L : CentroidBlock m) :
    (∃ i,L=pairSingletonJoin A (Fin.cases D B) i) ↔ (∃ i,L=exteriorSites A B D i) := by
  constructor
  · rintro ⟨i,e⟩
    refine pair_singleton_fin_five_cases (fun i=>L=pairSingletonJoin A (Fin.cases D B) i→_) (fun j h=>?_) (fun h=>?_)
      (fun j h=>?_) i e
    · refine ⟨exteriorSiteA j,?_⟩
      rw [exteriorSites_A]
      refine Fin.cases (fun h=>h) (fun k h=>?_) j h
      have Q : k.succ=(1:Fin 2) := Fin.ext (by have H:=k.isLt;change k.val+1=1;omega)
      rw [Q] at * <;> assumption
    · exact ⟨exteriorSiteD,by rw [exteriorSites_D];exact h⟩
    · exact ⟨exteriorSiteB j,by rw [exteriorSites_B];exact h⟩
  · rintro ⟨i,h⟩
    refine exterior_sites_cases (fun i=>L=exteriorSites A B D i→_) (fun j h=>?_) (fun j h=>?_) (fun h=>?_) i h
    · rw [exteriorSites_A] at h
      refine Fin.cases (fun h=>⟨0,h⟩) (fun k h=>⟨1,?_⟩) j h
      have Q : k.succ=(1:Fin 2) := Fin.ext (by have H:=k.isLt;change k.val+1=1;omega)
      rwa [Q] at h
    · exact ⟨j.succ.succ.succ,by rw [exteriorSites_B] at h;exact h⟩
    · exact ⟨2,by rw [exteriorSites_D] at h;exact h⟩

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
