import AWGNPairRegularFullSupportFreeRoom
import AWGNPairRegularFullSupportRates
import AWGNEighthRegularSpanningSelector

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_pos div_mul_cancel)

theorem pair_regular_coordinates {b d : Nat}
    (A : Fin 2→Fin d→R) (B : Fin b→Fin d→R) (α : Fin 2→R) (β : Fin b→R) :
    coordinates (pairRegularSites A B) (pairRegularSites α β)=
      (fun j=>coordinates A α j+coordinates B β j) := by
  funext j
  rw [coordinates,AwgnFieldProjection.finSum_partition (m:=2) (k:=b)]
  change finSum (fun i=>pairRegularSites α β (pairRegularA i)*pairRegularSites A B (pairRegularA i) j)+
    finSum (fun i=>pairRegularSites α β (pairRegularB i)*pairRegularSites A B (pairRegularB i) j)=_
  simp only [pairRegular_A,pairRegular_B]
  rfl

set_option maxHeartbeats 9400000 in
theorem pair_regular_full_support_raw_score_limits {m n d b k : Nat}
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : Fin 2→CentroidBlock m) (B : Fin b→CentroidBlock m)
    (F : Fin k→CentroidBlock m) (f : Fin k→Fin d→R)
    (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i)) (fg : ∀ i,good (F i))
    (fd : ∀ i j,F i≠pairRegularSites A B j) (inj : Function.Injective (pairRegularSites A B))
    (covers : ∀ i,(∀ j,o i≠pairRegularSites A B j)→∃ j,o i=F j)
    (fl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (f i j))
    (s w LA : Nat→R) (α α' : Nat→Fin 2→R) (β z : Nat→Fin b→R)
    (K H Q S G : R) (K0 : 0≤K) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (sp : ∀ t,0<s t) (wp : ∀ t,0<w t) (zp : ∀ t i,0<z t i) (βp : ∀ t i,0<β t i)
    (ap : ∀ t i,0<α t i) (ap' : ∀ t i,0<α' t i) (am : ∀ t,finSum (α t)=1)
    (lo : ∀ t i,α t i≤2*α' t i) (hi : ∀ t i,α' t i≤2*α t i)
    (c aDef : Fin b→R) (v : Fin b→Fin d→R) (cp : ∀ i,0<c i)
    (LA0 : ∀ t,0≤LA t)
    (major : ∀ t i,centroidRawProfile (Z t (A i))≤LA t*α t i)
    (shr : RealConverges (fun t=>s t*s t*LA t*finSum (fun i=>α t i*centroidRawProfile (Z t (A i)))) 0)
    (sL : RealConverges s 0) (wL : RealConverges w 0) (zL : ∀ i,RealConverges (fun t=>z t i) 0)
    (rw : RealConverges (fun t=>s t/w t) 0)
    (ra : ∀ i,RealConverges (fun t=>s t/(w t*α t i)) 0)
    (rz : ∀ i,RealConverges (fun t=>s t/z t i) 0)
    (rL : ∀ i,RealConverges (fun t=>w t*β t i/z t i) (c i))
    (AB : ∀ j,RealConverges (fun t=>w t*z t j*(K-dot (coordinates (fun i=>Z t (A i)) (α t)) (Z t (B j)))) (aDef j))
    (vL : ∀ i j,RealConverges (fun t=>z t i*Z t (B i) j) (v i j)) :
    let X := fun t i=>Z t (pairRegularSites A B i)
    let hw := fr.2.2.2.2.2.2.2.1
    let u := fun t=>pairRegularSites (α' t) (β t)
    let θ := fun t i=>u t i/finSum (u t)
    (∀ t j,coordinates (fun i=>orthogonalResidual (W t) (hw t) (X t i)) (u t) j=0) →
    (∀ t i,0<θ t i) ∧ (∀ t,finSum (θ t)=1) ∧
      ∀ i,RealConverges (fun t=>dot (coordinates (X t) (θ t)) (Z t (F i))) 0 := by
  intro X hw u θ eq
  let M := fun t=>1+finSum (β t)
  have norm t := pair_regular_mass_normalization (α t) (α' t) (β t) (am t) (ap' t) (βp t) (lo t) (hi t)
  have capAB t i j : dot (Z t (A i)) (Z t (B j))≤K := by
    have ne : A i≠B j := by
      intro h
      have h' : pairRegularSites A B (pairRegularA i)=pairRegularSites A B (pairRegularB j) := by
        simpa only [pairRegular_A,pairRegular_B] using h
      have h'' := congrArg Fin.val (inj h')
      change i.val=2+j.val at h''
      have I := i.isLt
      omega
    exact fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (ag i) (bg j) ne
  have SX t : pairRegularSites (fun i=>Z t (A i)) (fun i=>Z t (B i))=X t := by
    funext i
    refine Fin.addCases (motive:=fun i=>pairRegularSites (fun i=>Z t (A i)) (fun i=>Z t (B i)) i=X t i) ?_ ?_ i
    · intro i;change pairRegularSites (fun i=>Z t (A i)) _ (pairRegularA i)=X t (pairRegularA i)
      simp only [X,pairRegular_A]
    · intro i;change pairRegularSites (fun i=>Z t (A i)) _ (pairRegularB i)=X t (pairRegularB i)
      simp only [X,pairRegular_B]
  have SN t i : pairRegularSites (fun i=>centroidRawProfile (Z t (A i)))
      (fun i=>centroidRawProfile (Z t (B i))) i=centroidRawProfile (X t i) := by
    refine Fin.addCases (motive:=fun i=>pairRegularSites (fun i=>centroidRawProfile (Z t (A i)))
      (fun i=>centroidRawProfile (Z t (B i))) i=centroidRawProfile (X t i)) ?_ ?_ i
    · intro i;change pairRegularSites (fun i=>centroidRawProfile (Z t (A i))) _ (pairRegularA i)=centroidRawProfile (X t (pairRegularA i))
      simp only [X,pairRegular_A]
    · intro i;change pairRegularSites (fun i=>centroidRawProfile (Z t (A i))) _ (pairRegularB i)=centroidRawProfile (X t (pairRegularB i))
      simp only [X,pairRegular_B]
  have sh := pair_regular_full_support_sharp (fun t i=>Z t (A i)) (fun t i=>Z t (B i))
    α α' z β s w K c aDef v ap ap' βp wp zp cp am lo hi capAB AB zL vL ra rz rL
  have ⟨co,free⟩ := pair_regular_full_support_free_coarse s w LA (fun t i=>centroidRawProfile (Z t (A i)))
    α α' (fun t i=>centroidRawProfile (Z t (B i))) z β c sp wp zp βp cp ap am lo hi LA0
    (fun t i=>site_profile_ge_one (fun _ : Fin 1=>Z t (A i)) 0)
    (fun t i=>centroid_raw_profile_nonneg _) major shr sL wL zL rw rz rL (fun i=>fr.1 _ (bg i))
  have zero t : orthogonalResidual (W t) (hw t) (coordinates (X t) (θ t))=(fun _=>0) := by
    rw [weighted_projection_residual_commute]
    have T : θ t=(fun i=>(1/finSum (u t))*u t i) := by funext i;dsimp [θ];grind only
    rw [T,AwgnFieldProjection.coordinates_scale]
    funext j
    change (1/finSum (u t))*coordinates (fun i=>orthogonalResidual (W t) (hw t) (X t i)) (u t) j=0
    rw [eq,AwgnFieldToolkit.mul_zero]
  have gl : ∀ i,good (pairRegularSites A B i) := by
    refine Fin.addCases (motive:=fun i=>good (pairRegularSites A B i)) ?_ ?_
    · intro i;change good (pairRegularSites A B (pairRegularA i));simpa only [pairRegular_A] using ag i
    · intro i;change good (pairRegularSites A B (pairRegularB i));simpa only [pairRegular_B] using bg i
  have tp t i := (norm t).2.2.2.1 i
  have tm t := (norm t).2.2.2.2.1
  refine ⟨tp,tm,?_⟩
  exact pair_regular_raw_scores_from_physical_frame W W0 WL Z o good (pairRegularSites A B) gl
    (fun i j ne e=>ne (inj e)) F f fg fd covers fl s K H Q S G fr u θ M K0 sp
    (fun t=>(norm t).1) sL (fun t i=>(norm t).2.2.1 i) tp tm
    (fun t i=>((norm t).2.2.2.2.2 i).1) (fun t i=>((norm t).2.2.2.2.2 i).2)
    (by simpa only [SN,u] using co) (by simpa only [SX,u] using sh)
    (by simpa only [SN,M,u] using free) zero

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
