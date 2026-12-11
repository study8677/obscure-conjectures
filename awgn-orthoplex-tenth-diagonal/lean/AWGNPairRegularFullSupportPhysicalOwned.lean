import AWGNPairRegularFullSupportRawLower
import AWGNSpanningRegularPairExactBalance
import AWGNNormalizedPhysicalPairPacket

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_pos div_mul_cancel)

set_option maxHeartbeats 11500000 in
theorem physical_spanning_regular_pair_interior_scores_from_owned {m n b k : Nat}
    (W : Nat→Fin n→Fin (n+(b+1))→R) (W0 : Fin n→Fin (n+(b+1))→R)
    (WI : CoordinateIndependent W0) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+(b+1))→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : Fin 2→CentroidBlock m) (B : Fin b→CentroidBlock m)
    (F : Fin k→CentroidBlock m) (f : Fin k→Fin (n+(b+1))→R)
    (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i)) (fg : ∀ i,good (F i))
    (fd : ∀ i j,F i≠pairRegularSites A B j) (inj : Function.Injective (pairRegularSites A B))
    (covers : ∀ i,(∀ j,o i≠pairRegularSites A B j)→∃ j,o i=F j)
    (fl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (f i j))
    (s w LA : Nat→R) (α : Nat→Fin 2→R) (z : Nat→Fin b→R)
    (K H Q S G : R) (K0 : 0≤K) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (sp : ∀ t,0<s t) (wp : ∀ t,0<w t) (zp : ∀ t i,0<z t i)
    (am : ∀ t,finSum (α t)=1)
    (a x : Fin (n+(b+1))→R) (v : Fin b→Fin (n+(b+1))→R) (c : Fin b→R)
    (cp : ∀ i,0<c i) (ant : x=(fun j=> -(coordinates v c j)))
    (EI : CoordinateIndependent (Fin.cases (fun j=>a j/dot a a) v))
    (cross : ∀ i j,dot (W0 i) (Fin.cases (fun j=>a j/dot a a) v j)=0)
    (LA0 : ∀ t,0≤LA t)
    (major : ∀ t i,centroidRawProfile (Z t (A i))≤LA t*α t i)
    (shr : RealConverges (fun t=>s t*s t*LA t*finSum (fun i=>α t i*centroidRawProfile (Z t (A i)))) 0)
    (sL : RealConverges s 0) (wL : RealConverges w 0) (zL : ∀ i,RealConverges (fun t=>z t i) 0)
    (rz : ∀ i,RealConverges (fun t=>s t/z t i) 0)
    (vL : ∀ i j,RealConverges (fun t=>z t i*Z t (B i) j) (v i j)) :
    let hw := fr.2.2.2.2.2.2.2.1
    let U := fun t=>coordinates (fun i=>Z t (A i)) (α t)
    normalizedPhysicalPairPacket W hw (fun t i=>Z t (A i)) s α w a x →
    ∀ (Owned : Nat→Fin (n+(b+1))→R),
    (∀ j,RealConverges (fun t=>w t*Owned t j) (x j)) →
    (∀ i,RelativeScoreTail (fun t=>dot (U t) (Z t (B i)))
      (fun t=>dot (Owned t) (Z t (B i))) K) →
    (∀ i j,RealConverges (fun t=>z t i*orthogonalResidual (W t) (hw t) (Z t (B i)) j) (v i j)) →
    ∃ J : Nat,∃ θ : Nat→Fin (2+b)→R,
      (∀ t i,0<θ t i) ∧ (∀ t,finSum (θ t)=1) ∧
      ∀ i,RealConverges (fun t=>dot (coordinates (fun j=>Z (t+J) (pairRegularSites A B j)) (θ t))
        (Z (t+J) (F i))) 0 := by
  intro hw U PA Owned ownedL rel projB
  obtain ⟨αp,xL,_,sa,δ,_,δL,room⟩ := PA
  let Y := fun t i=>orthogonalResidual (W t) (hw t) (Z t (A i))
  let T := fun t i=>orthogonalResidual (W t) (hw t) (Z t (B i))
  have AB j := nested_fine_macro_deficit_limit U (fun t=>Z t (B j)) Owned (fun t=>Z t (B j))
    w (fun t=>z t j) K x (v j) (fun t=>le_of_lt (wp t)) (fun t=>le_of_lt (zp t j))
    wL (zL j) ownedL (vL j) (rel j)
  obtain ⟨J,α',β,box,βp,βL,zero⟩ := physical_pair_regular_full_support_exact_balance W W0
    (fun j=>a j/dot a a) v WI EI cross WL Y T α δ w z αp wp zp
    (fun t i j=>orthogonal_residual_spec _ _ _ _)
    (fun t i j=>orthogonal_residual_spec _ _ _ _) δL projB x c cp ant xL room
  let Sh := fun (f : Nat→R) (c : R) (P : RealConverges f c)=>convergence_after_common_tail f c P J
  have sw : RealConverges (fun t=>s t/w t) 0 := by
    apply nested_room_from_pointwise_comparison s (fun t=>w t*α t 0) w 1
      (fun t=>le_of_lt (sp t)) (fun t=>mul_pos (wp t) (αp t 0)) wp (by grind only) ?_ (sa 0)
    intro t
    have U := nonnegative_finSum_term_le (α t) (fun i=>le_of_lt (αp t i)) 0
    rw [am t] at U
    have M := AwgnFieldToolkit.mul_le_mul_of_nonneg_left U (le_of_lt (wp t))
    grind only
  let θ := fun t i=>pairRegularSites (α' t) (β t) i/finSum (pairRegularSites (α' t) (β t))
  refine ⟨J,θ,?_⟩
  have zj t : (fun i=>orthogonalResidual (W (t+J)) (hw (t+J)) (Z (t+J) (pairRegularSites A B i)))=
      pairRegularSites (Y (t+J)) (T (t+J)) := by
    funext i
    refine Fin.addCases (motive:=fun i=>orthogonalResidual (W (t+J)) (hw (t+J))
      (Z (t+J) (pairRegularSites A B i))=pairRegularSites (Y (t+J)) (T (t+J)) i) ?_ ?_ i
    · intro i
      change orthogonalResidual (W (t+J)) (hw (t+J)) (Z (t+J) (pairRegularSites A B (pairRegularA i)))=
        pairRegularSites (Y (t+J)) (T (t+J)) (pairRegularA i)
      simp only [Y,pairRegular_A]
    · intro i
      change orthogonalResidual (W (t+J)) (hw (t+J)) (Z (t+J) (pairRegularSites A B (pairRegularB i)))=
        pairRegularSites (Y (t+J)) (T (t+J)) (pairRegularB i)
      simp only [T,pairRegular_B]
  exact pair_regular_full_support_raw_score_limits (fun t=>W (t+J)) W0 (fun i j=>Sh _ _ (WL i j))
    (fun t=>Z (t+J)) o good A B F f ag bg fg fd inj covers (fun i j=>Sh _ _ (fl i j))
    (fun t=>s (t+J)) (fun t=>w (t+J)) (fun t=>LA (t+J)) (fun t=>α (t+J)) α' β (fun t=>z (t+J))
    K H Q S G K0 (physical_mixed_frame_tail_shift Z W o good s K H Q S G J fr)
    (fun t=>sp _) (fun t=>wp _) (fun t=>zp _) βp (fun t=>αp _) (fun t i=>(box t i).1) (fun t=>am _)
    (fun t i=>(box t i).2.1) (fun t i=>(box t i).2.2) c (fun j=> -(dot x (v j))) v cp
    (fun t=>LA0 _) (fun t=>major _) (Sh _ _ shr) (Sh _ _ sL) (Sh _ _ wL) (fun i=>Sh _ _ (zL i))
    (Sh _ _ sw) (fun i=>Sh _ _ (sa i)) (fun i=>Sh _ _ (rz i)) βL
    (fun j=>Sh _ _ (AB j)) (fun i j=>Sh _ _ (vL i j))
    (fun t j=>by rw [zj,pair_regular_coordinates];exact zero t j)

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
