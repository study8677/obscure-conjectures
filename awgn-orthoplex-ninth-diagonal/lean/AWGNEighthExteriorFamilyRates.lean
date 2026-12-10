import AWGNEighthExteriorFiveSites

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_pos)

def exteriorLocalSite : Fin 5→Fin 2 := exteriorSites id id 0

def exteriorRefWeights (a b : Fin 2→R) : Fin 3→Fin 2→R :=
  exteriorGroupValues a b (Fin.cases 1 (fun _=>0))

def exteriorGroupRows {X : Type} (A B : Fin 2→X) (D : X) : Fin 3→Fin 2→X :=
  exteriorGroupValues A B (fun _=>D)

theorem exterior_recover_group_row {X : Type} (A B : Fin 2→X) (D : X) i :
    exteriorGroupRows A B D (exteriorGroups i) (exteriorLocalSite i)=exteriorSites A B D i := by
  refine exterior_sites_cases (fun i=>exteriorGroupRows A B D (exteriorGroups i) (exteriorLocalSite i)=exteriorSites A B D i)
    (fun i=>?_) (fun i=>?_) ?_ i <;>
  simp only [exteriorGroups,exteriorLocalSite,exteriorSites_A,exteriorSites_B,exteriorSites_D] <;> rfl

theorem exterior_recover_group_weight (a b : Fin 2→R) i :
    exteriorRefWeights a b (exteriorGroups i) (exteriorLocalSite i)=exteriorSites a b 1 i := by
  refine exterior_sites_cases
    (fun i=>exteriorRefWeights a b (exteriorGroups i) (exteriorLocalSite i)=exteriorSites a b 1 i)
    (fun i=>?_) (fun i=>?_) ?_ i <;>
  simp only [exteriorGroups,exteriorLocalSite,exteriorSites_A,exteriorSites_B,exteriorSites_D] <;> rfl

theorem exterior_group_ref_weights (a b : Fin 2→R)
    (a0 : ∀ i,0≤a i) (b0 : ∀ i,0≤b i) (a1 : finSum a=1) (b1 : finSum b=1) :
    ∀ i,(∀ j,0≤exteriorRefWeights a b i j) ∧ finSum (exteriorRefWeights a b i)=1 := by
  apply exterior_groups_cases
  · exact ⟨a0,a1⟩
  · exact ⟨b0,b1⟩
  · refine ⟨fun j=>Fin.cases (show (0:R)≤1 by grind only) (fun _=>AwgnFieldToolkit.le_refl) j,?_⟩
    change finSum (Fin.cases (1:R) (fun _ : Fin 1=>0))=1
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size]
    change (1:R)+(0+0)=1
    grind only

theorem exterior_group_projection {d : Nat} (A B : Fin 2→Fin d→R) (D : Fin d→R) (a b : Fin 2→R) :
    ∀ i,coordinates (exteriorGroupRows A B D i) (exteriorRefWeights a b i)=
      exteriorGroupValues (coordinates A a) (coordinates B b) D i := by
  apply exterior_groups_cases
  · rfl
  · rfl
  · funext j
    change coordinates (fun _ : Fin 2=>D) (Fin.cases 1 (fun _=>0)) j=D j
    unfold coordinates
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size]
    change (1:R)*D j+(0*D j+0)=D j
    grind only

theorem exterior_group_cross_dominance {d : Nat}
    (A B : Fin 2→Fin d→R) (D : Fin d→R) (a b : Fin 2→R) (K : R)
    (a0 : ∀ i,0≤a i) (b0 : ∀ i,0≤b i) (a1 : finSum a=1) (b1 : finSum b=1)
    (cap : ∀ i j,exteriorGroups i≠exteriorGroups j→dot (exteriorSites A B D i) (exteriorSites A B D j)≤K) :
    let g := exteriorGroups
    let f := exteriorGroupValues (coordinates A a) (coordinates B b) D
    let Gap := fun i j=>K-dot (f i) (f j)
    ∀ i j,g i≠g j→0≤Gap (g i) (g j) ∧
      (exteriorSites a b 1 i*exteriorSites a b 1 j)*(K-dot (exteriorSites A B D i) (exteriorSites A B D j))≤Gap (g i) (g j) := by
  intro g f Gap i j ne
  have wc : ∀ g h,g≠h→∀ u v,dot (exteriorGroupRows A B D g u) (exteriorGroupRows A B D h v)≤K := by
    apply exterior_group_pair_cases
    · intro u v
      change dot (A u) (B v)≤K
      simpa only [exteriorSites_A,exteriorSites_B] using cap (exteriorSiteA u) (exteriorSiteB v) (by
        simp only [exteriorGroups,exteriorSites_A,exteriorSites_B];decide)
    · intro u v
      change dot (A u) D≤K
      simpa only [exteriorSites_A,exteriorSites_D] using cap (exteriorSiteA u) exteriorSiteD (by
        simp only [exteriorGroups,exteriorSites_A,exteriorSites_D];decide)
    · intro u v
      change dot (B u) (A v)≤K
      simpa only [exteriorSites_A,exteriorSites_B] using cap (exteriorSiteB u) (exteriorSiteA v) (by
        simp only [exteriorGroups,exteriorSites_A,exteriorSites_B];decide)
    · intro u v
      change dot (B u) D≤K
      simpa only [exteriorSites_B,exteriorSites_D] using cap (exteriorSiteB u) exteriorSiteD (by
        simp only [exteriorGroups,exteriorSites_B,exteriorSites_D];decide)
    · intro u v
      change dot D (A v)≤K
      simpa only [exteriorSites_A,exteriorSites_D] using cap exteriorSiteD (exteriorSiteA v) (by
        simp only [exteriorGroups,exteriorSites_A,exteriorSites_D];decide)
    · intro u v
      change dot D (B v)≤K
      simpa only [exteriorSites_B,exteriorSites_D] using cap exteriorSiteD (exteriorSiteB v) (by
        simp only [exteriorGroups,exteriorSites_B,exteriorSites_D];decide)
  have weights l := exterior_group_ref_weights a b a0 b0 a1 b1 l
  have H := weighted_centroid_deficit_dominates_individual (exteriorGroupRows A B D (g i))
    (exteriorGroupRows A B D (g j)) (exteriorRefWeights a b (g i)) (exteriorRefWeights a b (g j)) K
    (weights _).1 (weights _).1 (weights _).2 (weights _).2 (wc _ _ ne)
  change _∧_ at H
  rw [exterior_group_projection,exterior_group_projection] at H
  refine ⟨H.1,?_⟩
  have e := H.2 (exteriorLocalSite i) (exteriorLocalSite j)
  dsimp only [g] at e
  simpa only [exterior_recover_group_row,exterior_recover_group_weight] using e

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
