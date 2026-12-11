import AWGNEighthPairRegularPhysicalRouting
import AWGNPairRegularFullSupportPhysicalOwned
import AWGNPhysicalDualPairNormalizer
import AWGNCoveringOwnerFullNormalLimits
import AWGNSimplexSingletonReferenceBasis
import AWGNMovingFullNormalSolve

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_pos div_mul_cancel)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 12000000 in
theorem eighth_pair_regular_divergent_interior_route {m n k : Nat}
    (W : Nat→Fin n→Fin (n+4)→R) (W0 : Fin n→Fin (n+4)→R)
    (WI : CoordinateIndependent W0) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+4)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : Fin 2→CentroidBlock m) (B : Fin 3→CentroidBlock m) (F : Fin k→CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i)) (fg : ∀ i,good (F i))
    (fd : ∀ i j,F i≠pairRegularSites A B j) (inj : Function.Injective (pairRegularSites A B))
    (covers : ∀ i,(∀ j,o i≠pairRegularSites A B j)→∃ j,o i=F j)
    (v : CentroidBlock m→Fin (n+4)→R) (ω : CentroidBlock m→R)
    (s : Nat→R) (K H Q S G : R) (K0 : 0≤K) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (sp : ∀ t,0<s t) (sL : RealConverges s 0)
    (w : Nat→CentroidBlock m→R) (w0 : ∀ t D,0≤w t D)
    (wl : ∀ D,good D→RealConverges (fun t=>w t D) (ω D))
    (vl : ∀ D,good D→∀ j,RealConverges (fun t=>w t D*Z t D j) (v D j))
    (mass : ∀ D,good D→ω D+coordSize (v D)=1)
    (az : ∀ i,ω (A i)=0) (d : R) (dp : 0<d) (Ad : ∀ j,v (A 1) j= -(d*v (A 0) j))
    (bz : ∀ i,ω (B i)=0) (VI : CoordinateIndependent (fun i=>v (B i)))
    (an : ∀ i,dot (W0 i) (v (A 0))=0) (bn : ∀ i j,dot (W0 i) (v (B j))=0)
    (abor : ∀ i,dot (v (A 0)) (v (B i))=0)
    (f : Fin k→Fin (n+4)→R) (fl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (f i j))
    (fn : ∀ i j,dot (W0 j) (f i)=0) (afor : ∀ i,dot (v (A 0)) (f i)=0)
    (r : Nat) (p : Fin r→Fin n) (hp : ∀ t,CoordinateIndependent (fun i=>W t (p i)))
    (α : Nat→Fin 2→R) (αp : ∀ t i,0<α t i) (α1 : ∀ t,finSum (α t)=1)
    (LA : Nat→R) (LA0 : ∀ t,0≤LA t) (major : ∀ t i,centroidRawProfile (Z t (A i))≤LA t*α t i)
    (shr : RealConverges (fun t=>s t*s t*LA t*finSum (fun i=>α t i*centroidRawProfile (Z t (A i)))) 0)
    (probe : Nat→Fin (n+4)→R) (probeL : ∀ j,RealConverges (fun t=>probe t j) (v (A 0) j))
    (x : Fin (n+4)→R) (xW : ∀ i,dot (W0 i) x=0) (xP : 0<dot x x)
    (c : Fin 3→R) (cp : ∀ i,0<c i) (ant : x=(fun j=> -(coordinates (fun i=>v (B i)) c j)))
    (pol : ∀ i j,dot (v (B i)) (f j)=0) :
    let U := fun t=>coordinates (fun i=>Z t (A i)) (α t)
    let P := fun t=>orthogonalResidual (fun i=>W t (p i)) (hp t) (U t)
    let q := fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0
    (∀ t,dot (probe t) (P t)=0) → RealConverges q 0 →
    (∀ j,RealConverges (fun t=>q t*P t j) (x j)) →
    (∀ i,RelativeScoreTail (fun t=>dot (U t) (Z t (B i))) (fun t=>dot (P t) (Z t (B i))) K) →
    ∃ J : Nat,∃ θ : Nat→Fin 5→R,
      (∀ t i,0<θ t i) ∧ (∀ t,finSum (θ t)=1) ∧ (∀ i j,f i j=0) ∧
      ∀ i,RealConverges (fun t=>dot (coordinates (fun j=>Z (t+J) (pairRegularSites A B j)) (θ t))
        (Z (t+J) (F i))) 0 := by
  intro U P q pO qL xL rel
  let z := fun t i=>compactSiteWeight (fun _ : Fin 1=>Z t (B i)) 0
  have zP t i : 0<z t i := compact_weight_positive _ _
  have ap0 : 0<dot (v (A 0)) (v (A 0)) := centroid_heavy_self_positive _
    (by simpa only [az,AwgnFieldToolkit.zero_add] using mass _ (ag 0))
  have xl : ∃ j,x j≠0 := by
    classical
    by_cases E : ∃ j,x j≠0
    · exact E
    · have V : x=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun h=>E ⟨j,h⟩))
      rw [V,AwgnFieldProjection.dot_zero_right] at xP
      exact False.elim (by grind only)
  have profA i := inverse_profile_preserves_limits (fun t (_ : Fin 1)=>Z t (A i)) (fun t=>w t (A i)) 0
    (ω (A i)) (v (A i)) (fun t=>w0 t _) (wl _ (ag i)) (vl _ (ag i)) (mass _ (ag i))
  have profB i := inverse_profile_preserves_limits (fun t (_ : Fin 1)=>Z t (B i)) (fun t=>w t (B i)) 0
    (ω (B i)) (v (B i)) (fun t=>w0 t _) (wl _ (bg i)) (vl _ (bg i)) (mass _ (bg i))
  have zL i : RealConverges (fun t=>z t i) 0 := by simpa only [bz] using (profB i).1
  have rz i : RealConverges (fun t=>s t/z t i) 0 := by
    have Eq t : s t/z t i=s t*centroidRawProfile (Z t (B i)) := by
      have H : z t i*centroidRawProfile (Z t (B i))=1 := compact_weight_profile_mass _ _
      have I := div_mul_cancel (a:=s t) (show z t i≠0 by have P:=zP t i;grind only)
      have J := div_mul_cancel (a:=1) (show z t i≠0 by have P:=zP t i;grind only)
      grind only
    simpa only [Eq] using fr.1 _ (bg i)
  let N := fun j=>v (A 0) j/dot (v (A 0)) (v (A 0))
  have Eq : N=(fun j=>(1/dot (v (A 0)) (v (A 0)))*v (A 0) j) := by funext j;dsimp [N];grind only
  have pos : 0<dot N N := by
    have J := inverse_positive_of_positive _ ap0
    rw [Eq,dot_scale_right_real,dot_scale_left_real]
    exact mul_pos J (mul_pos J ap0)
  have no i : dot N (v (B i))=0 := by rw [Eq,dot_scale_left_real,abor,AwgnFieldToolkit.mul_zero]
  have wp i j : dot (W0 i) (Fin.cases N (fun l=>v (B l)) j)=0 := by
    refine Fin.cases ?_ (fun l=>bn i l) j
    change dot (W0 i) N=0
    rw [Eq,dot_scale_right_real,an,AwgnFieldToolkit.mul_zero]
  have Ei := append_singleton_orthogonal_basis_general (fun i=>v (B i)) N VI pos no
  have PA : normalizedPhysicalPairPacket W (fr.2.2.2.2.2.2.2.1) (fun t i=>Z t (A i)) s α q (v (A 0)) x := 
    ⟨αp,physical_opposite_pair_full_normalizer W W0 WL Z o good s K H Q S G fr A ag p hp
      α αp α1 q (fun _=>compact_weight_positive _ _) (fun i=>v (A i)) x xl xW d dp Ad ap0
      probe probeL (fun i=> (profA i).2) xL pO⟩
  have proj i := raw_normal_compact_limit_preserved W W0 (fr.2.2.2.2.2.2.2.1) WI WL
    (fun t=>Z t (B i)) (fun t=>z t i) (v (B i)) (fun j=>bn j i) (profB i).2
  obtain ⟨J,θ,tp,tm,res⟩ := physical_spanning_regular_pair_interior_scores_from_owned W W0 WI WL
    Z o good A B F f ag bg fg fd inj covers fl s q LA α z K H Q S G K0 fr sp
    (fun _=>compact_weight_positive _ _) zP α1 (v (A 0)) x (fun i=>v (B i)) c cp ant Ei wp LA0 major shr
    sL qL zL rz (fun i=>(profB i).2) PA P xL rel proj
  obtain ⟨N0,H⟩ := moving_normal_space_probes_exact_zero (fun _=>W0) W0 (Fin.cases N (fun i=>v (B i)))
    WI Ei wp (fun i j=>limit_const _)
  refine ⟨J,θ,tp,tm,?_,res⟩
  intro i
  apply H N0 (Nat.le_refl _) (f i) (fn i)
  intro j
  refine Fin.cases ?_ (fun l=>pol l i) j
  change dot N (f i)=0
  rw [Eq,dot_scale_left_real,afor,AwgnFieldToolkit.mul_zero]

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
