import AWGNEighthNestedPhysicalFinalScores
import AWGNEighthNestedPacketTransport
import AWGNEighthNestedReferenceFrame
import AWGNEighthPairSingletonSubsequenceRichRoute
import AWGNEighthPairSingletonSubsequenceRoute
import AWGNEighthCoupledPhysicalLineFrame
import AWGNTwoMacroLineRoutes
import AWGNEighthPairSingletonLabelInjection

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 11000000 in
theorem eighth_fixed_antipodal_pair_singleton_complete_routes {m n k : Nat}
    (W : Nat→Fin n→Fin (n+4)→R) (W0 : Fin n→Fin (n+4)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (orth : (∀ i,dot (W0 i) (W0 i)=1) ∧ (∀ i j,i≠j→dot (W0 i) (W0 j)=0))
    (Z : Nat→CentroidBlock m→Fin (n+4)→R) (o : Fin n→CentroidBlock m)
    (good : CentroidBlock m→Prop) (s : Nat→R)
    (K H Q S G : R) (K0 : 0≤K) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A B : Fin 2→CentroidBlock m) (D : CentroidBlock m) (F : Fin k→CentroidBlock m)
    (α β : Nat→Fin 2→R) (w u : Nat→R) (M : R)
    (a b c p q : Fin (n+4)→R) (v : Fin 2→Fin (n+4)→R) (f : Fin k→Fin (n+4)→R)
    (PA QB : Nat→Fin (n+4)→R)
    (base : ExteriorPairCoveringProjectedPacket W Z o good A α s w K 0 p PA)
    (recv : ExteriorPairCoveringProjectedPacket W Z o good B β s u K M q QB)
    (pq : RelativeScoreTail (fun t=>dot (coordinates (fun i=>Z t (A i)) (α t))
      (coordinates (fun i=>Z t (B i)) (β t))) (fun t=>dot (PA t) (QB t)) K)
    (sp : ∀ t,0<s t) (sL : RealConverges s 0)
    (wp : ∀ t,0<w t) (up : ∀ t,0<u t) (wL : RealConverges w 0) (uL : RealConverges u M)
    (am : ∀ t,finSum (α t)=1) (bm : ∀ t,finSum (β t)=1)
    (shA : ∃ massA : Nat→R,(∀ t,0≤massA t) ∧
      (∀ t i,centroidRawProfile (Z t (A i))≤massA t*α t i) ∧
      RealConverges (fun t=>s t*s t*massA t*finSum (fun i=>α t i*centroidRawProfile (Z t (A i)))) 0)
    (rho : R) (rhop : 0<rho) (b0 : v 0=b) (b1 : ∀ j,v 1 j= -(rho*b j))
    (an : ∀ i,dot (W0 i) a=0) (bn : ∀ i,dot (W0 i) b=0) (cn : ∀ i,dot (W0 i) c=0)
    (ap : 0<dot a a) (bp : 0<dot b b) (cp : 0<dot c c)
    (ab : dot a b=0) (ac : dot a c=0) (bc : dot b c=0)
    (qn : ∀ i,dot (W0 i) q=0) (qa : dot a q=0) (qb : dot b q=0)
    (fn : ∀ j i,dot (W0 i) (f j)=0) (fa : ∀ i,dot a (f i)=0) (fb : ∀ i,dot b (f i)=0)
    (qnz : M=0→0<dot q q) (fg : ∀ i,good (F i))
    (fl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (f i j))
    (ant : ∃ x y:R,0<x ∧ 0<y ∧ ∀ j,x*p j+y*c j=0)
    (inj0 : Function.Injective (exteriorSites A B D))
    (gl0 : ∀ i,good (exteriorSites A B D i)) (fd0 : ∀ i j,F i≠exteriorSites A B D j)
    (finite0 : ∀ E,good E→(∀ i,E≠exteriorSites A B D i)→∃ y : Fin (n+4)→R,∀ j,RealConverges (fun t=>Z t E j) (y j))
    (covers : ∀ i,(∀ j,o i≠exteriorSites A B D j)→∃ j,o i=F j)
    (val : CentroidBlock m→Fin (n+4)→R)
    (va : val (A 0)=a) (vb : val (B 0)=b) (vd : val D=c) :
    let hw := fr.2.2.2.2.2.2.2.1
    let src : Fin 3→CentroidBlock m := Fin.cases D B
    let comp := fun t i=>compactSiteWeight (fun _ : Fin 1=>Z t (src i)) 0
    (∀ i,RealConverges (fun t=>comp t i) 0) →
    (∀ j,RealConverges (fun t=>comp t 0*Z t D j) (c j)) →
    (∀ i j,RealConverges (fun t=>comp t i.succ*Z t (B i) j) (v i j)) →
    normalizedPhysicalPairPacket W hw (fun t i=>Z t (A i)) s α w a p →
    (M=0→normalizedPhysicalPairPacket W hw (fun t i=>Z t (B i)) s β u b q) →
    EighthPhysicalExteriorRates W hw W0 Z s K A B D α β w u val p q 0 M →
    ∃ (σ : Nat→Nat),StrictSteps σ ∧ ∃ (Θ : Nat→Fin 2→R) (μ : Nat→R),
      (∀ t j,0≤Θ t j) ∧ (∀ t,0≤μ t) ∧ (∀ t,finSum (Θ t)+μ t=1) ∧
      let U := fun t j=>coordinates (fun i=>Z (σ t) (A i)) (Θ t) j+μ t*Z (σ t) D j
      let V := fun t=>coordinates (fun i=>Z (σ t) (B i)) (β (σ t))
      let Rf := fun t i=>Z (σ t) (F i)
      (HasTargetDotEdges (k+1) (fun t=>Fin.cases (U t) (Fin.cases (V t) (Rf t))) ∨
       HasTargetDotEdges (k+1) (fun t=>Fin.cases (U t) (Rf t)) ∨
       HasTargetDotEdges (k+1) (fun t=>Fin.cases (V t) (Rf t))) ∨
      (∃ J : Nat,∃ θ : Nat→Fin 5→R,
        (∀ t i,0<θ t i) ∧ (∀ t,finSum (θ t)=1) ∧ (∀ i j,f i j=0) ∧
        ∀ i,RealConverges (fun t=>dot (coordinates (fun j=>Z (σ (t+J)) (exteriorSites A B D j))
          (θ t)) (Z (σ (t+J)) (F i))) 0) := by
  intro hw src comp compL dRaw bRaw PA0 PB0 rates
  obtain ⟨massA,hA,maj,shr⟩ := shA
  let lab := pairSingletonJoin A src
  have WI := AwgnFieldProjection.orthogonal_independent W0 (fun i h=>by have E:=orth.1 i;grind only) orth.2
  have M0 : 0≤M := by
    by_cases H : 0≤M
    · exact H
    · have p : 0< -M := by grind only
      obtain ⟨N,NH⟩ := uL _ p
      have H := (NH N (by omega)).1
      have J := up N
      grind only
  have su : RealConverges (fun t=>s t/u t) 0 := by
    by_cases pos : 0<M
    · have E := limit_mul _ _ _ _ sL (convergent_inverse_of_positive_limit u M pos uL)
      rw [AwgnFieldToolkit.zero_mul] at E
      have H : (fun t=>s t*(1/u t))=(fun t=>s t/u t) := by funext t;grind only
      rwa [H] at E
    · have PB := PB0 (show M=0 by grind only)
      exact normal_owner_rate_above_convex_atom s u (fun t=>β t 0) up (fun t=>PB.1 t 0)
        (fun t=>by have H:=nonnegative_finSum_term_le _ (fun i=>le_of_lt (PB.1 t i)) 0;rwa [bm] at H)
        (PB.2.2.2.1 0)
  have inj : Function.Injective lab := eighth_pair_singleton_label_injective A B D inj0
  have gl i : good (lab i) := by
    have H : ∃ j,lab i=exteriorSites A B D j := (pair_singleton_new_labels_range A B D (lab i)).1 ⟨i,rfl⟩
    obtain ⟨j,h⟩ := H
    rw [h];exact gl0 j
  have fd i j : F i≠lab j := fun H=>by
    obtain ⟨r,h⟩ := (pair_singleton_new_labels_range A B D (F i)).1 ⟨j,H⟩
    exact fd0 i r h
  have finite (E : CentroidBlock m) (eg : good E) (h : ∀ i,E≠lab i) : ∃ y : Fin (n+4)→R,∀ j,RealConverges (fun t=>Z t E j) (y j) := by
    apply finite0 E eg
    intro i H
    obtain ⟨j,J⟩ := (pair_singleton_new_labels_range A B D E).2 ⟨i,H⟩
    exact h j J
  have nD j : D≠B j := fun H=>by
    have Eq := inj (show lab 2=lab j.succ.succ.succ from H)
    have V:=congrArg Fin.val Eq
    change 2=j.val+1+1+1 at V
    omega
  have nFA i j : F i≠A j := fd0 i (exteriorSiteA j) ∘ (fun h=>h.trans (exteriorSites_A A B D j).symm)
  have rawCap := fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have dg : good D := gl 2
  obtain ⟨d,dp,anti⟩ := antipodal_positive_pair_ratio p c ant
  have pc0 : dot p q≤0 :=
    normalized_relative_pair_score_nonpositive _ PA QB w u K 0 M p q pq
      (fun t=>le_of_lt (wp t)) (fun t=>le_of_lt (up t)) wL uL (by rw [AwgnFieldToolkit.zero_mul]) base.1 recv.1
  have qc0 : dot q c≤0 :=
    normalized_relative_pair_score_nonpositive _ QB (fun t=>Z t D) u (fun t=>comp t 0) K M 0 q c
      (recv.2.2.1 D dg nD) (fun t=>le_of_lt (up t)) (fun t=>le_of_lt (compact_weight_positive _ _))
      uL (compL 0) (by rw [AwgnFieldToolkit.mul_zero]) recv.1 dRaw
  have qc : dot c q=0 := by
    have H := pair_opposite_polar_zero q c p d dp anti qc0 (by rw [dot_comm];exact pc0)
    exact H
  have fc i : dot c (f i)=0 := by
    have cPol : dot c (f i)≤0 :=
      projected_polar_from_diverging_anchor (fun t=>Z t D) (fun t=>Z t (F i)) (fun t=>comp t 0) c (f i) K
        (fun t=>le_of_lt (compact_weight_positive _ _)) (compL 0) dRaw (fl i)
        (fun t=>rawCap t _ _ dg (fg i) (Ne.symm (by simpa only [exteriorSites_D] using fd0 i exteriorSiteD)))
    have pPol : dot p (f i)≤0 :=
      normalized_relative_pair_score_nonpositive _ PA (fun t=>Z t (F i)) w (fun _=>1) K 0 1 p (f i)
        (base.2.2.1 _ (fg i) (nFA i)) (fun t=>le_of_lt (wp t)) (fun _=>by grind only) wL (limit_const 1)
        (by rw [AwgnFieldToolkit.zero_mul]) base.1 (fun j=>by simpa only [Lean.Grind.Semiring.one_mul] using fl i j)
    exact pair_opposite_polar_zero (f i) c p d dp anti (by rw [dot_comm];exact cPol) (by rw [dot_comm];exact pPol)
  obtain ⟨σ,σs,Θ,μ,Θ0,μ0,Θ1,result⟩ := eighth_fixed_antipodal_pair_singleton_subsequence_rich_routes W W0 WL WI Z o good s K H Q S G K0 fr
    A B D F α β w u massA M a b c p q v f PA QB base recv sp sL wp up wL uL M0 su am hA maj shr
    rho rhop b0 b1 an bn cn ap bp cp ab ac bc qn qa qb qc fn fa fb fc qnz fg fl ant gl inj fd finite compL dRaw bRaw PA0

  refine ⟨σ,σs,Θ,μ,Θ0,μ0,Θ1,?_⟩
  rcases result with Ed|ans
  · exact Or.inl Ed
  · obtain ⟨MZ,FZ,lam,κ,x,e,ep,prec,κL,μp,weights,ratio,xL,small,xP,antiX,rel⟩ := ans
    have u0 : RealConverges u 0 := by rwa [MZ] at uL
    have rates0 : EighthPhysicalExteriorRates W hw W0 Z s K A B D α β w u val p q 0 0 := by
      simpa only [MZ] using rates
    obtain ⟨E,EI,cross,eA,eD,eB,eQ⟩ := eighth_nested_reference_frame W0 a b c q
      ap bp cp (qnz MZ) ab ac bc qa qb qc an bn cn qn
    let L := fun (f : Nat→R) (c : R) (P : RealConverges f c)=>limit_along_strict_steps f c P σ σs
    have wu := limit_mul _ _ _ _ wL u0
    rw [AwgnFieldToolkit.zero_mul] at wu
    have packA := nested_normalized_pair_packet_along W hw _ s α w a p σ σs PA0
    have packB := nested_normalized_pair_packet_along W hw _ s β u b q σ σs (PB0 MZ)
    have phys := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G σ σs fr
    obtain ⟨J,θ,tp,tm,score⟩ := eighth_nested_physical_final_scores
      (fun t=>W (σ t)) W0 WI (fun i j=>L _ _ (WL i j)) (fun t=>Z (σ t)) o good (fun t=>s (σ t))
      K H Q S G K0 phys A B D F gl0 inj0 fg fd0 covers f (fun i j=>L _ _ (fl i j))
      (fun t=>α (σ t)) (fun t=>β (σ t)) Θ (fun t=>w (σ t)) (fun t=>u (σ t)) lam μ κ val p q x
      (fun t=>sp _) (fun t=>wp _) (fun t=>up _) (fun t=>(prec t).1) μp (fun t=>(prec t).2)
      (fun t i=>(weights t i).1) (fun t=>am _) (fun t=>bm _) Θ1
      (fun t i=>(weights t i).2.1) (fun t i=>(weights t i).2.2)
      (L _ _ sL) (L _ _ u0) κL E EI cross (by simpa only [va] using eA) (by simpa only [vd] using eD)
      (by simpa only [vb] using eB) eQ xP antiX (by simpa only [va] using packA) (by simpa only [vb] using packB)
      (nested_exterior_rates_along W hw W0 Z s K A B D α β w u val p q 0 0 σ σs rates0 wu)
      ⟨e,ep,ratio⟩ xL small rel
    exact Or.inr ⟨J,θ,tp,tm,FZ,score⟩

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
