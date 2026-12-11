import AWGNEighthPairSingletonPhysicalCross
import AWGNEighthPairSingletonPhysicalCoefficient
import AWGNEighthPairSingletonCoupledInstantiation
import AWGNEighthExteriorPairSingletonFullRate
import AWGNCoveringPairPacketShift
import AWGNNormalizePairSingletonVirtualMass
import AWGNPhysicalFourInteriorResult

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (div_mul_cancel mul_pos le_of_lt)

set_option maxHeartbeats 5200000 in
theorem eighth_antipodal_pair_singleton_cross_coefficients_and_ratio {m n d : Nat}
    (W : Nat→Fin n→Fin d→R) (Z : Nat→CentroidBlock m→Fin d→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop) (s : Nat→R)
    (K H Q S G : R) (K0 : 0≤K) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A B : Fin 2→CentroidBlock m) (D : CentroidBlock m)
    (α β : Nat→Fin 2→R) (w u massA : Nat→R) (M : R) (a p q vD : Fin d→R)
    (PA QB : Nat→Fin d→R)
    (base : ExteriorPairCoveringProjectedPacket W Z o good A α s w K 0 p PA)
    (recv : ExteriorPairCoveringProjectedPacket W Z o good B β s u K M q QB)
    (sp : ∀ t,0<s t) (sL : RealConverges s 0)
    (wp : ∀ t,0<w t) (up : ∀ t,0<u t) (wL : RealConverges w 0) (uL : RealConverges u M)
    (su : RealConverges (fun t=>s t/u t) 0)
    (am : ∀ t,finSum (α t)=1)
    (m0 : ∀ t,0≤massA t)
    (maj : ∀ t i,centroidRawProfile (Z t (A i))≤massA t*α t i)
    (shrA : RealConverges (fun t=>s t*s t*massA t*finSum (fun i=>α t i*centroidRawProfile (Z t (A i)))) 0)
    (an : 0<dot a a) (vn : 0<dot vD vD) (av : dot a vD=0)
    (ant : ∃ b c:R,0<b ∧ 0<c ∧ ∀ j,b*p j+c*vD j=0) :
    let hw := fr.2.2.2.2.2.2.2.1
    let tail : Fin 3→CentroidBlock m := Fin.cases D B
    let lab := pairSingletonJoin A tail
    let comp := fun t i=>compactSiteWeight (fun _ : Fin 1=>Z t (tail i)) 0
    (∀ i,good (lab i)) → Function.Injective lab →
    (∀ E,good E→(∀ i,E≠lab i)→∃ y : Fin d→R,∀ j,RealConverges (fun t=>Z t E j) (y j)) →
    (∀ i,RealConverges (fun t=>comp t i) 0) →
    (∃ v : Fin 3→Fin d→R,∀ i j,RealConverges (fun t=>comp t i*Z t (tail i) j) (v i j)) →
    normalizedPhysicalPairPacket W hw (fun t i=>Z t (A i)) s α w a p →
    (∀ j,RealConverges (fun t=>comp t 0*orthogonalResidual (W t) (hw t) (Z t D) j) (vD j)) →
    ∃ J : Nat,∃ Θ : Nat→Fin 2→R,∃ lam mu : Nat→R,∃ rawWeight : Nat→Fin 5→R,
      (∀ t,0<lam t ∧ 0<mu t ∧ lam t+mu t=1) ∧ (∀ t,finSum (Θ t)=lam t) ∧
      (∀ t i,0<Θ t i ∧ lam t*α (t+J) i≤2*Θ t i ∧ Θ t i≤2*(lam t*α (t+J) i)) ∧
      (∀ t i,pairSingletonActive i=true→rawWeight t i=pairSingletonRawWeights Θ mu t i) ∧
      (∃ c:R,0<c ∧ RealConverges (fun t=>(w (t+J)/lam t)*mu t/comp (t+J) 0) c) ∧
      let U := fun t j=>coordinates (fun i=>Z (t+J) (A i)) (Θ t) j+mu t*Z (t+J) D j
      let V := fun t=>coordinates (fun i=>Z (t+J) (B i)) (β (t+J))
      let P := fun t=>orthogonalResidual (W (t+J)) (hw (t+J)) (U t)
      let Q := fun t=>orthogonalResidual (W (t+J)) (hw (t+J)) (V t)
      (∀ t,dot a (P t)=0 ∧ dot vD (P t)=0) ∧
      (∀ j,RealConverges (fun t=>(w (t+J)/lam t)*P t j) 0) ∧
      (∃ N : Nat,RelativeScoreTail (fun t=>dot (U (t+N)) (V (t+N)))
        (fun t=>dot (P (t+N)) (Q (t+N))) K) ∧
      (∃ N : Nat,∃ e : Nat→R,(∀ t,0≤e t) ∧ RealConverges e 0 ∧
        ∀ t i,realAbs (projectionCoefficients (W ((t+N)+J)) (hw ((t+N)+J)) (U (t+N)) i) ≤
          e t*(match virtualOwnerTag lab (o i) with | some j=>rawWeight (t+N) j/s ((t+N)+J) | none=>1)) := by
  intro hw tail lab comp goodLab inj free compL heavy norms dL
  have bp := norms.1
  have rate := norms.2.2.2.1
  have wRate := normal_owner_rate_above_convex_atom s w (fun t=>α t 0) wp (fun t=>bp t 0)
    (fun t=>by have H:=nonnegative_finSum_term_le _ (fun i=>le_of_lt (bp t i)) 0;rwa [am] at H) (rate 0)
  let z := fun t=>comp t 0
  have zp t : 0<z t := compact_weight_positive _ _
  obtain ⟨c,cp,J,θ,r,rp,rr,tm,box,zero,full⟩ := eighth_pair_singleton_fixed_probe_full_rate W hw
    (fun t i=>Z t (A i)) (fun t=>Z t D) α s w z a p vD wp zp am an vn av ant norms dL
  have shift (V : Nat→R) (x : R) (H : RealConverges V x) := convergence_after_common_tail V x H J
  have ⟨lms,eqs,gL,gS⟩ := normalize_pair_singleton_virtual_masses (fun t=>s (t+J)) (fun t=>w (t+J))
    (fun t=>z (t+J)) r c (shift _ _ wRate) (shift _ _ wL) (shift _ _ (compL 0))
    (fun t=>le_of_lt (sp (t+J))) (fun t=>wp _) (fun t=>zp _) rp rr
  let lam := fun t=>(1:R)/(1+r t)
  let mu := fun t=>r t*lam t
  let eta := fun t=>lam t/w (t+J)
  let corr := fun t=>w (t+J)*r t/z (t+J)
  let Θ := fun t i=>lam t*θ t i
  have mass t : finSum (Θ t)=lam t := by
    dsimp only [Θ]
    rw [AwgnFieldProjection.finSum_scale,tm]
    grind only
  have box' t i : 0<Θ t i ∧ lam t*α (t+J) i≤2*Θ t i ∧ Θ t i≤2*(lam t*α (t+J) i) := by
    have pos : 0<lam t := (lms t).1
    have L := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (box t i).2.1 (le_of_lt pos)
    have U := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (box t i).2.2 (le_of_lt pos)
    have H := div_mul_cancel (a:=α (t+J) i) (b:=2) (by grind only)
    exact ⟨mul_pos pos (box t i).1,by dsimp only [Θ];grind only,by dsimp only [Θ];grind only⟩
  let ZA := fun t=>Z (t+J)
  let WA := fun t=>W (t+J)
  let sa := fun t=>s (t+J)
  let fr' := physical_mixed_frame_tail_shift Z W o good s K H Q S G J fr
  have F := eighth_pair_singleton_physical_cross_after_balance WA ZA o good sa K H Q S G K0 fr'
    A B D (fun t=>α (t+J)) (fun t=>β (t+J)) Θ (fun t=>w (t+J)) (fun t=>u (t+J))
    lam mu (fun t=>massA (t+J)) eta corr 0 M c p q (fun t=>PA (t+J)) (fun t=>QB (t+J))
    (exterior_covering_pair_packet_shift _ _ _ _ _ _ _ _ _ _ _ _ J base)
    (exterior_covering_pair_packet_shift _ _ _ _ _ _ _ _ _ _ _ _ J recv)
    (fun t=>sp _) (shift _ _ sL) (fun t=>wp _) (fun t=>up _) (shift _ _ wL) (shift _ _ uL)
    (shift _ _ su) (fun t i=>bp _ _) (fun t=>am _) (fun t i=>(box' t i).1) mass lms
    (fun t i=>(box' t i).2) (fun t=>(eqs t).1) (fun t=>(eqs t).2.1) cp rr gL gS
    (fun t=>(eqs t).2.2.1) (fun t=>m0 _) (fun t i=>maj _ _) (shift _ _ shrA) (fun i=>shift _ _ (rate i))
    goodLab inj (fun E g ne=>by
      obtain ⟨y,yL⟩ := free E g ne
      exact ⟨y,fun j=>shift _ _ (yL j)⟩) (fun i=>shift _ _ (compL i))
    (by obtain ⟨v,vL⟩:=heavy;exact ⟨v,fun i j=>shift _ _ (vL i j)⟩) (fun t=>(eqs t).2.2.2)
  have coef := eighth_pair_singleton_coefficient_tail_after_balance WA ZA o good sa K H Q S G fr'
    A B D (fun t=>α (t+J)) Θ (fun t=>w (t+J)) lam mu (fun t=>massA (t+J))
    eta corr 0 c p (fun t=>PA (t+J))
    (exterior_covering_pair_packet_shift _ _ _ _ _ _ _ _ _ _ _ _ J base)
    (fun t=>sp _) (shift _ _ sL) (fun t=>wp _) (shift _ _ wL)
    (fun t i=>bp _ _) (fun t=>am _) (fun t i=>(box' t i).1) mass lms
    (fun t i=>(box' t i).2) (fun t=>(eqs t).1) (fun t=>(eqs t).2.1) cp rr gL gS
    (fun t=>(eqs t).2.2.1) (fun t=>m0 _) (fun t i=>maj _ _) (shift _ _ shrA) (fun i=>shift _ _ (rate i))
    goodLab inj (fun E g ne=>by
      obtain ⟨y,yL⟩ := free E g ne
      exact ⟨y,fun j=>shift _ _ (yL j)⟩) (fun i=>shift _ _ (compL i))
    (by obtain ⟨v,vL⟩:=heavy;exact ⟨v,fun i j=>shift _ _ (vL i j)⟩) (fun t=>(eqs t).2.2.2)
  obtain ⟨N,F⟩ := F
  let Rm := fun t=>orthogonalResidual (W (t+J)) (hw (t+J))
    (fun j=>coordinates (fun i=>Z (t+J) (A i)) (θ t) j+r t*Z (t+J) D j)
  let P := fun t=>orthogonalResidual (W (t+J)) (hw (t+J))
    (fun j=>coordinates (fun i=>Z (t+J) (A i)) (Θ t) j+mu t*Z (t+J) D j)
  have P_eq t : P t=(fun j=>lam t*Rm t j) := by
    dsimp only [P,Rm]
    rw [←fixed_frame_residual_scale]
    congr 1
    funext j
    have H : coordinates (fun i=>Z (t+J) (A i)) (Θ t) j=
        lam t*coordinates (fun i=>Z (t+J) (A i)) (θ t) j := by
      unfold coordinates
      rw [←AwgnFieldProjection.finSum_scale]
      congr 1
      funext i
      dsimp only [Θ]
      grind only
    rw [H]
    dsimp only [mu]
    grind only
  have zero' t : dot a (P t)=0 ∧ dot vD (P t)=0 := by
    rw [P_eq,dot_scale_right_real,dot_scale_right_real]
    have h := zero t
    change dot a (Rm t)=0 ∧ dot vD (Rm t)=0 at h
    rw [h.1,h.2,AwgnFieldToolkit.mul_zero]
    exact ⟨rfl,rfl⟩
  have full' j : RealConverges (fun t=>(w (t+J)/lam t)*P t j) 0 := by
    have E : (fun t=>(w (t+J)/lam t)*P t j)=(fun t=>w (t+J)*Rm t j) := by
      funext t
      rw [P_eq]
      have Q := div_mul_cancel (a:=w (t+J)) (show lam t≠0 by have h:=(lms t).1;grind only)
      grind only
    rw [E]
    exact full j
  let rawWeight := fun t=>pairSingletonJoin (Θ t) (fun i : Fin 3=>Fin.cases (mu t)
    (fun j : Fin 2=>eta t*comp (t+J) j.succ) i)
  refine ⟨J,Θ,lam,mu,rawWeight,lms,mass,box',?_,?_,?_⟩
  · intro t i h
    refine pair_singleton_fin_five_cases (fun i=>pairSingletonActive i=true→
      rawWeight t i=pairSingletonRawWeights Θ mu t i) (fun a=>?_) (fun _=>rfl) (fun _ h=>by cases h) i h
    refine Fin.cases (fun _=>rfl) (fun k=>?_) a
    have E : k.succ=(1:Fin 2) := Fin.ext (by have K:=k.isLt;change k.val+1=1;omega)
    rw [E];intro _;rfl
  · refine ⟨c,cp,?_⟩
    have E : (fun t=>(w (t+J)/lam t)*mu t/comp (t+J) 0)=(fun t=>w (t+J)*r t/z (t+J)) := by
      funext t
      have X := div_mul_cancel (a:=w (t+J)) (show lam t≠0 by have H:=(lms t).1;grind only)
      change (w (t+J)/lam t)*(r t*lam t)/z (t+J)=_
      have A : (w (t+J)/lam t)*(r t*lam t)=w (t+J)*r t := by grind only
      rw [A]
    rwa [E]
  · intro U V P Q
    exact ⟨zero',full',⟨N,F⟩,coef⟩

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
