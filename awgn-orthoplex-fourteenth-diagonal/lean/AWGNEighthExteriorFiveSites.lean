import AWGNPhysicalMultipleOwnerRawReceiver
import AWGNEighthExteriorInteriorProjection

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)

def exteriorSiteA (i : Fin 2) : Fin 5 := Fin.castAdd 3 i
def exteriorSiteB (i : Fin 2) : Fin 5 := Fin.natAdd 2 (Fin.castAdd 1 i)
def exteriorSiteD : Fin 5 := Fin.natAdd 2 (Fin.natAdd 2 (0:Fin 1))

def exteriorSites {X : Type} (a b : Fin 2→X) (d : X) : Fin 5→X :=
  Fin.addCases (motive:=fun _=>X) a (Fin.addCases (motive:=fun _=>X) b (fun _ : Fin 1=>d))

@[simp] theorem exteriorSites_A {X : Type} (a b : Fin 2→X) (d : X) (i : Fin 2) :
    exteriorSites a b d (exteriorSiteA i)=a i := by
  simp only [exteriorSites,exteriorSiteA,Fin.addCases_left]
@[simp] theorem exteriorSites_B {X : Type} (a b : Fin 2→X) (d : X) (i : Fin 2) :
    exteriorSites a b d (exteriorSiteB i)=b i := by
  simp only [exteriorSites,exteriorSiteB,Fin.addCases_right,Fin.addCases_left]
@[simp] theorem exteriorSites_D {X : Type} (a b : Fin 2→X) (d : X) :
    exteriorSites a b d exteriorSiteD=d := by
  simp only [exteriorSites,exteriorSiteD,Fin.addCases_right]

theorem exterior_sites_cases (P : Fin 5→Prop)
    (a : ∀ i,P (exteriorSiteA i)) (b : ∀ i,P (exteriorSiteB i)) (d : P exteriorSiteD) :
    ∀ i,P i := by
  intro i
  refine Fin.addCases (m:=2) (n:=3) a (fun j=>?_) i
  refine Fin.addCases (m:=2) (n:=1) b (fun k=>?_) j
  have E : k=0 := Subsingleton.elim _ _
  subst k
  exact d

def exteriorGroups : Fin 5→Fin 3 := exteriorSites (fun _=>0) (fun _=>1) 2

def exteriorGroupValues {X : Type} (a b d : X) : Fin 3→X :=
  Fin.cases a (Fin.cases b (fun _ : Fin 1=>d))

theorem exterior_groups_cases (P : Fin 3→Prop) (a : P 0) (b : P 1) (d : P 2) : ∀ i,P i := by
  intro i
  refine Fin.cases a (fun i=>?_) i
  refine Fin.cases b (fun i=>?_) i
  have E : i=0 := Subsingleton.elim _ _
  subst i
  exact d

theorem exterior_sites_finSum (a b : Fin 2→R) (d : R) :
    finSum (exteriorSites a b d)=finSum a+finSum b+d := by
  unfold exteriorSites
  rw [AwgnFieldProjection.finSum_partition (m:=2) (k:=3)]
  simp only [Fin.addCases_left,Fin.addCases_right]
  rw [AwgnFieldProjection.finSum_partition (m:=2) (k:=1)]
  simp only [Fin.addCases_left,Fin.addCases_right,AwgnFieldProjection.finSum_succ,
    AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
  grind only

theorem exterior_sites_coordinates {d : Nat}
    (a b : Fin 2→Fin d→R) (e : Fin d→R) (u v : Fin 2→R) (w : R) :
    coordinates (exteriorSites a b e) (exteriorSites u v w)=
      (fun j=>coordinates a u j+coordinates b v j+w*e j) := by
  funext j
  have H : (fun i=>exteriorSites u v w i*exteriorSites a b e i j)=
      exteriorSites (fun i=>u i*a i j) (fun i=>v i*b i j) (w*e j) := by
    funext i
    refine exterior_sites_cases (fun i=>exteriorSites u v w i*exteriorSites a b e i j =
      exteriorSites (fun i=>u i*a i j) (fun i=>v i*b i j) (w*e j) i) (fun i=>?_) (fun i=>?_) ?_ i <;>
    simp only [exteriorSites_A,exteriorSites_B,exteriorSites_D]
  unfold coordinates
  rw [H,exterior_sites_finSum]

theorem exterior_groups_rates {X : Type} (u v w : X) :
    exteriorGroupValues u v w 0=u ∧ exteriorGroupValues u v w 1=v ∧ exteriorGroupValues u v w 2=w :=
  ⟨rfl,rfl,rfl⟩

theorem exterior_group_pair_cases (P : Fin 3→Fin 3→Prop)
    (ab : P 0 1) (ad : P 0 2) (ba : P 1 0) (bd : P 1 2) (da : P 2 0) (db : P 2 1) :
    ∀ i j,i≠j→P i j := by
  intro i j
  refine exterior_groups_cases (fun i=>i≠j→P i j) ?_ ?_ ?_ i
  · exact exterior_groups_cases (fun j=>_→P 0 j) (fun h=>False.elim (h rfl)) (fun _=>ab) (fun _=>ad) j
  · exact exterior_groups_cases (fun j=>_→P 1 j) (fun _=>ba) (fun h=>False.elim (h rfl)) (fun _=>bd) j
  · exact exterior_groups_cases (fun j=>_→P 2 j) (fun _=>da) (fun _=>db) (fun h=>False.elim (h rfl)) j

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
