import AWGNEighthAntipodalPairSingletonRatioPacket
import AWGNNestedPhysicalLineAntipodal
import AWGNEighthPairSingletonPhysicalLineRoutes
import AWGNCoveringOwnerFullNormalLimits
import AWGNEighthPairSingletonLabelInjection
import AWGNSecondPhysicalResidualClose

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 7500000 in
theorem eighth_fixed_antipodal_pair_singleton_subsequence_rich_routes {m n k : Nat}
    (W : Nat→Fin n→Fin (n+4)→R) (W0 : Fin n→Fin (n+4)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (WI : CoordinateIndependent W0)
    (Z : Nat→CentroidBlock m→Fin (n+4)→R) (o : Fin n→CentroidBlock m)
    (good : CentroidBlock m→Prop) (s : Nat→R)
    (K H Q S G : R) (K0 : 0≤K) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A B : Fin 2→CentroidBlock m) (D : CentroidBlock m) (F : Fin k→CentroidBlock m)
    (α β : Nat→Fin 2→R) (w u massA : Nat→R) (M : R)
    (a b c p q : Fin (n+4)→R) (v : Fin 2→Fin (n+4)→R) (f : Fin k→Fin (n+4)→R)
    (PA QB : Nat→Fin (n+4)→R)
    (base : ExteriorPairCoveringProjectedPacket W Z o good A α s w K 0 p PA)
    (recv : ExteriorPairCoveringProjectedPacket W Z o good B β s u K M q QB)
    (sp : ∀ t,0<s t) (sL : RealConverges s 0)
    (wp : ∀ t,0<w t) (up : ∀ t,0<u t) (wL : RealConverges w 0) (uL : RealConverges u M)
    (M0 : 0≤M) (su : RealConverges (fun t=>s t/u t) 0)
    (am : ∀ t,finSum (α t)=1)
    (m0 : ∀ t,0≤massA t)
    (maj : ∀ t i,centroidRawProfile (Z t (A i))≤massA t*α t i)
    (shrA : RealConverges (fun t=>s t*s t*massA t*finSum (fun i=>α t i*centroidRawProfile (Z t (A i)))) 0)
    (rho : R) (rhop : 0<rho) (b0 : v 0=b) (b1 : ∀ j,v 1 j= -(rho*b j))
    (an : ∀ i,dot (W0 i) a=0) (bn : ∀ i,dot (W0 i) b=0) (cn : ∀ i,dot (W0 i) c=0)
    (ap : 0<dot a a) (bp : 0<dot b b) (cp : 0<dot c c)
    (ab : dot a b=0) (ac : dot a c=0) (bc : dot b c=0)
    (qn : ∀ i,dot (W0 i) q=0) (qa : dot a q=0) (qb : dot b q=0) (qc : dot c q=0)
    (fn : ∀ j i,dot (W0 i) (f j)=0) (fa : ∀ i,dot a (f i)=0) (fb : ∀ i,dot b (f i)=0) (fc : ∀ i,dot c (f i)=0)
    (qnz : M=0→0<dot q q) (fg : ∀ i,good (F i))
    (fl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (f i j))
    (ant : ∃ x y:R,0<x ∧ 0<y ∧ ∀ j,x*p j+y*c j=0) :
    let hw := fr.2.2.2.2.2.2.2.1
    let src : Fin 3→CentroidBlock m := Fin.cases D B
    let lab := pairSingletonJoin A src
    let comp := fun t i=>compactSiteWeight (fun _ : Fin 1=>Z t (src i)) 0
    (∀ i,good (lab i)) → Function.Injective lab → (∀ i j,F i≠lab j) →
    (∀ E,good E→(∀ i,E≠lab i)→∃ y : Fin (n+4)→R,∀ j,RealConverges (fun t=>Z t E j) (y j)) →
    (∀ i,RealConverges (fun t=>comp t i) 0) →
    (∀ j,RealConverges (fun t=>comp t 0*Z t D j) (c j)) →
    (∀ i j,RealConverges (fun t=>comp t i.succ*Z t (B i) j) (v i j)) →
    normalizedPhysicalPairPacket W hw (fun t i=>Z t (A i)) s α w a p →
    ∃ (σ : Nat→Nat),StrictSteps σ ∧ ∃ (Θ : Nat→Fin 2→R) (μ : Nat→R),
      (∀ t j,0≤Θ t j) ∧ (∀ t,0≤μ t) ∧ (∀ t,finSum (Θ t)+μ t=1) ∧
      let U := fun t j=>coordinates (fun i=>Z (σ t) (A i)) (Θ t) j+μ t*Z (σ t) D j
      let V := fun t=>coordinates (fun i=>Z (σ t) (B i)) (β (σ t))
      let Rf := fun t i=>Z (σ t) (F i)
      (HasTargetDotEdges (k+1) (fun t=>Fin.cases (U t) (Fin.cases (V t) (Rf t))) ∨
       HasTargetDotEdges (k+1) (fun t=>Fin.cases (U t) (Rf t)) ∨
       HasTargetDotEdges (k+1) (fun t=>Fin.cases (V t) (Rf t))) ∨
      (M=0 ∧ (∀ i j,f i j=0) ∧
       ∃ (l κ : Nat→R) (x : Fin (n+4)→R),∃ e:R,0<e ∧
        (∀ t,0<l t ∧ 0<κ t) ∧ RealConverges κ 0 ∧ (∀ t,0<μ t) ∧
        (∀ t i,0<Θ t i ∧ l t*α (σ t) i≤2*Θ t i ∧ Θ t i≤2*(l t*α (σ t) i)) ∧
        RealConverges (fun t=>(w (σ t)/l t)*μ t/comp (σ t) 0) e ∧
        let P := fun t=>orthogonalResidual (W (σ t)) (hw (σ t)) (U t)
        let Q := fun t=>orthogonalResidual (W (σ t)) (hw (σ t)) (V t)
        (∀ j,RealConverges (fun t=>κ t*P t j) (x j)) ∧
        (∀ j,RealConverges (fun t=>(w (σ t)/l t)*P t j) 0) ∧ 0<dot x x ∧
        (∃ r:R,0<r ∧ ∀ j,x j= -(r*q j)) ∧
        RelativeScoreTail (fun t=>dot (U t) (V t)) (fun t=>dot (P t) (Q t)) K) := by
  intro hw src lab comp gl inj fd finite compL dRaw bRaw PA0
  have dL := raw_normal_compact_limit_preserved W W0 hw WI WL (fun t=>Z t D) (fun t=>comp t 0) c cn dRaw
  have vN (i : Fin 2) j : dot (W0 j) (v i)=0 := by
    refine Fin.cases ?_ (fun k=>?_) i
    · rw [b0];exact bn j
    · have E : k.succ=(1:Fin 2) := Fin.ext (by have H:=k.isLt;change k.val+1=1;omega)
      rw [E]
      have F : v 1=(fun j=>(-rho)*b j) := by funext j;rw [b1];grind only
      rw [F,dot_scale_right_real,bn,AwgnFieldToolkit.mul_zero]
  have vL i := raw_normal_compact_limit_preserved W W0 hw WI WL (fun t=>Z t (B i)) (fun t=>comp t i.succ)
    (v i) (vN i) (bRaw i)
  have QL := exterior_covering_full_macro_compact_limit W W0 WL Z o good B β s u K H Q S G M q QB qn recv fr
  have heavy : ∃ v' : Fin 3→Fin (n+4)→R,∀ i j,RealConverges (fun t=>comp t i*Z t (src i) j) (v' i j) :=
    ⟨Fin.cases c v,fun i j=>Fin.cases (dRaw j) (fun i=>bRaw i j) i⟩
  obtain ⟨J,Θ,l,μ,rawWeight,lm,tm,box,wg,⟨firstC,firstCp,firstRatio⟩,zero,first,⟨i,UV⟩,⟨j,eps,ep0,epL,coef⟩⟩ :=
    eighth_antipodal_pair_singleton_cross_coefficients_and_ratio W Z o good s K H Q S G K0 fr A B D α β w u massA M a p q c PA QB
      base recv sp sL wp up wL uL su am m0 maj shrA ap cp ac ant gl inj finite compL heavy PA0 dL
  let N := i+j
  let U := fun t r=>coordinates (fun i=>Z ((t+N)+J) (A i)) (Θ (t+N)) r+μ (t+N)*Z ((t+N)+J) D r
  let P := fun t=>orthogonalResidual (W ((t+N)+J)) (hw ((t+N)+J)) (U t)
  let S1 := fun t (_ : Fin 1)=>P t
  obtain ⟨τ,ts,ω,x,bds,ωL,xL,compact,_,_⟩ := simultaneous_compact_mixed_scale S1
  let g := fun t=>τ t+N
  let σ := fun t=>g t+J
  have gS : StrictSteps g := fun t=>Nat.add_lt_add_right (ts t) N
  have σS : StrictSteps σ := fun t=>Nat.add_lt_add_right (gS t) J
  let κ := fun t=>compactSiteWeight (S1 (τ t)) 0
  let w' := fun t=>W (σ t)
  let z' := fun t=>Z (σ t)
  let s' := fun t=>s (σ t)
  let u' := fun t=>u (σ t)
  let β' := fun t=>β (σ t)
  let Θ' := fun t=>Θ (g t)
  let μ' := fun t=>μ (g t)
  let e' := fun t=>eps (τ t+i)
  let rawW' := fun t=>rawWeight (g t)
  let QB' := fun t=>QB (σ t)
  let fr' := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G σ σS fr
  have along (g : Nat→R) (a : R) (h : RealConverges g a) := limit_along_strict_steps g a h σ σS
  have eL' : RealConverges e' 0 :=
    limit_along_strict_steps _ _ epL (fun t=>τ t+i) (fun t=>Nat.add_lt_add_right (ts t) i)
  have nor : ∀ t,dot a (P (τ t))=0 ∧ dot c (P (τ t))=0 := fun t=>zero (g t)
  have p' t : 0≤κ t := le_of_lt (compact_weight_positive _ _)
  have pNZ (h : ω 0=0) : 0<dot (x 0) (x 0) :=
    centroid_heavy_self_positive _ (by simpa only [h,AwgnFieldToolkit.zero_add] using compact 0)
  have Br : ExteriorPairCoveringProjectedPacket w' z' o good B β' s' u' K M q QB' := by
    obtain ⟨P,Mm,cap,⟨e,e0,⟨l,eL⟩,ax⟩,⟨r,idx,ro,w,ow,cov,eq⟩⟩ := recv
    refine ⟨fun j=>along _ _ (P j),Mm,?_,⟨fun t=>e (σ t),fun t=>e0 _,⟨l,along _ _ eL⟩,fun t=>ax _⟩,
      ⟨r,idx,ro,fun t=>w (σ t),ow,cov,fun t=>eq _⟩⟩
    intro D dg nd
    obtain ⟨Cp,er,ab,er0,ab0,erL,abL,B⟩ := cap D dg nd
    exact ⟨fun t=>Cp _,fun t=>er (σ t),fun t=>ab (σ t),fun t=>er0 _,fun t=>ab0 _,along _ _ erL,
      along _ _ abL,fun t=>B _⟩
  have E1 t : (τ t+i)+j=g t := by dsimp [g,N];omega
  have E2 t : (τ t+j)+i=g t := by dsimp [g,N];omega
  let Ua := fun l r=>coordinates (fun i=>Z (l+J) (A i)) (Θ l) r+μ l*Z (l+J) D r
  let Va := fun l=>coordinates (fun i=>Z (l+J) (B i)) (β (l+J))
  let Pa := fun l=>orthogonalResidual (W (l+J)) (hw (l+J)) (Ua l)
  let Qa := fun l=>orthogonalResidual (W (l+J)) (hw (l+J)) (Va l)
  have co := fun t r=>coef (τ t+i) r
  have co' t r : realAbs (projectionCoefficients (W (σ t)) (hw (σ t)) (Ua (g t)) r)≤
      e' t*(match virtualOwnerTag lab (o r) with | some i=>rawW' t i/s (σ t) | none=>1) := by
    let Tm := fun l=>realAbs (projectionCoefficients (W (l+J)) (hw (l+J)) (Ua l) r)
    let Rx := fun l=>match virtualOwnerTag lab (o r) with | some i=>rawWeight l i/s (l+J) | none=>1
    have H : Tm ((τ t+i)+j)≤e' t*Rx ((τ t+i)+j) := co t r
    rw [E1] at H
    exact H
  have uv : RelativeScoreTail (fun t=>dot (Ua (g t)) (Va (g t))) (fun t=>dot (Pa (g t)) (Qa (g t))) K := by
    obtain ⟨cp,e,a,e0,a0,eL,aL,cond⟩ := UV
    let l := fun t=>τ t+j
    have lS : StrictSteps l := fun t=>Nat.add_lt_add_right (ts t) j
    have cps t : dot (Ua (l t+i)) (Va (l t+i))≤K := cp (l t)
    have H t : realAbs (dot (Ua (l t+i)) (Va (l t+i))-dot (Pa (l t+i)) (Qa (l t+i)))≤
        e (l t)*(K-dot (Ua (l t+i)) (Va (l t+i)))+a (l t) := cond (l t)
    have eq t : l t+i=g t := E2 t
    refine ⟨fun t=>by change dot (Ua (g t)) (Va (g t))≤K;rw [←eq t];exact cps t,fun t=>e (l t),fun t=>a (l t),
      fun t=>e0 _,fun t=>a0 _,limit_along_strict_steps _ _ eL l lS,limit_along_strict_steps _ _ aL l lS,fun t=>?_⟩
    dsimp only;rw [←eq t];exact H t
  have result := eighth_pair_singleton_physical_line_routes_after_balance w' W0 (fun i j=>along _ _ (WL i j)) WI
    z' o good s' K H Q S G K0 fr' A B D F Θ' β' μ' e' κ u' rawW' (ω 0) M a b c (x 0) q v f QB' Br
    (fun t=>sp _) (along _ _ sL) (fun t=>ep0 _) eL' p' (ωL 0) (bds 0).1
    (fun t=>up _) (along _ _ uL) M0 (fun t i=>le_of_lt (box _ i).1) (fun t=>le_of_lt (lm _).2.1)
    (fun t=>by change finSum (Θ (g t))+μ (g t)=1;rw [tm];exact (lm _).2.2) rho rhop b0 b1 an bn cn ap bp cp ab ac bc qn qa qb qc fn fa fb fc pNZ qnz fg
    (fun i j=>along _ _ (fl i j)) gl inj fd (fun E eg out=>by
      obtain ⟨q,qL⟩ := finite E eg out
      exact ⟨q,fun j=>along _ _ (qL j)⟩)
    (fun t i h=>wg _ i h) co' nor (fun i=>along _ _ (compL i.succ))
    (fun i j=>along _ _ (vL i j)) (xL 0) (fun j=>along _ _ (QL j)) uv
  refine ⟨σ,σS,Θ',μ',fun t i=>le_of_lt (box _ i).1,fun t=>le_of_lt (lm _).2.1,
    fun t=>by change finSum (Θ (g t))+μ (g t)=1;rw [tm];exact (lm _).2.2,?_⟩
  rcases result with rout|rout|rout|rout
  · exact Or.inl (Or.inl rout)
  · exact Or.inl (Or.inr (Or.inl rout))
  · exact Or.inl (Or.inr (Or.inr rout))
  · obtain ⟨ω0,M0,xq,f0⟩ := rout
    have wx i : dot (W0 i) (x 0)=0 :=
      moving_normal_scaled_residual_perpendicular w' W0 (fun t=>P (τ t)) κ (x 0)
        (fun i j=>along _ _ (WL i j)) (xL 0) (fun t i=>orthogonal_residual_spec _ _ _ i) i
    have xa : dot a (x 0)=0 :=
      fixed_probe_scaled_limit_perpendicular a (x 0) (fun t=>P (τ t)) κ (xL 0) (fun t=>(nor t).1)
    have xc : dot c (x 0)=0 :=
      fixed_probe_scaled_limit_perpendicular c (x 0) (fun t=>P (τ t)) κ (xL 0) (fun t=>(nor t).2)
    have Conseq := eighth_pair_singleton_normalized_atoms_and_finite_cross w' z' o good s' K H Q S G K0 fr'
      A B D Θ' μ' e' κ rawW' (ω 0) (x 0) v (fun t=>sp _) (along _ _ sL) (fun t=>ep0 _) eL'
      p' (ωL 0) (fun t i=>le_of_lt (box _ i).1) (fun t=>le_of_lt (lm _).2.1)
      (fun t=>by change finSum (Θ (g t))+μ (g t)=1;rw [tm];exact (lm _).2.2) gl inj
      (fun E eg h=>by
        obtain ⟨r,rL⟩ := finite E eg h
        exact ⟨r,fun j=>along _ _ (rL j)⟩)
      (fun t i h=>wg _ i h) co' (fun i=>along _ _ (compL i.succ))
      (fun i j=>along _ _ (vL i j)) (xL 0)
    have xb : dot b (x 0)=0 := pair_opposite_polar_zero (x 0) b (v 1) rho rhop b1
      (by rw [←b0];exact Conseq.1 0) (Conseq.1 1)
    obtain ⟨hi,norm⟩ := eighth_coupled_physical_union_line W0 a b c WI an bn cn ap bp cp ab ac bc
    have anti := fixed_compressed_line_antipodal _ hi (x 0) q (norm (x 0) wx xa xb xc)
      (norm q qn qa qb qc) (pNZ ω0) (qnz M0) (le_of_lt xq)
    refine Or.inr ⟨M0,f0,fun t=>l (g t),κ,x 0,firstC,firstCp,
      fun t=>⟨(lm _).1,compact_weight_positive _ _⟩,?_,fun t=>(lm _).2.1,fun t i=>box _ i,
      limit_along_strict_steps _ _ firstRatio g gS,xL 0,(fun j=>limit_along_strict_steps _ _ (first j) g gS),pNZ ω0,anti,uv⟩
    rw [←ω0];exact ωL 0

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
