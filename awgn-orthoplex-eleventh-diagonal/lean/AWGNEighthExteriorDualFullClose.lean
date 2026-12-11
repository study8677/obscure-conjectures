import AWGNEighthDivergentDualPhysicalClose
import AWGNEighthExteriorDualScoreAndRate
import AWGNEighthZeroMergePolarClique
import AWGNEighthExteriorAntipodalDualWithScore
import AWGNEighthBoundedMergePolarClique
import AWGNEighthExteriorDualFiniteScore
import AWGNEighthMergedOneLine
import AWGNEighthExteriorDualSingletonScore
import AWGNRelativeScoreFinitePrefix
import AWGNPhysicalFourInteriorResult

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg)

set_option maxHeartbeats 8400000 in
theorem eighth_exterior_antipodal_dual_full_close {m n k : Nat}
    (W : Nat→Fin n→Fin (n+4)→R) (W0 : Fin n→Fin (n+4)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+4)→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A B : Fin 2→CentroidBlock m) (E : CentroidBlock m)
    (F : Fin k→CentroidBlock m) (f : Fin k→Fin (n+4)→R)
    (inj : ∀ i j,exteriorSites A B E i=exteriorSites A B E j→i=j)
    (fg : ∀ i,good (F i)) (fd : ∀ i j,F i≠exteriorSites A B E j)
    (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i)) (eg : good E)
    (ab : ∀ i j,A i≠B j) (ae : ∀ i,A i≠E) (be : ∀ i,B i≠E)
    (coverage : ∀ i,(∀ j,o i≠A j)→(∀ j,o i≠B j)→o i≠E→∃ j,o i=F j)
    (fl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (f i j))
    (s w u : Nat→R) (K H Q C G : R) (K0 : 0≤K)
    (frame : PhysicalMixedFrameTail Z W o good s K H Q C G)
    (α β : Nat→Fin 2→R)
    (sp : ∀ t,0<s t) (sL : RealConverges s 0)
    (am : ∀ t,finSum (α t)=1) (bm : ∀ t,finSum (β t)=1)
    (wp : ∀ t,0<w t) (up : ∀ t,0<u t)
    (wl : RealConverges w 0) (ul : RealConverges u 0)
    (v : CentroidBlock m→Fin (n+4)→R) (p q : Fin (n+4)→R)
    (qp : 0<dot q q) (AB : dot (v (A 0)) (v (B 0))=0)
    (qn : ∀ j,dot (W0 j) q=0) (yn : ∀ j,dot (W0 j) (v E)=0)
    (f0 : ∀ i j,dot (W0 j) (f i)=0)
    (eA : dot (v (A 0)) (v E)=0) (eB : dot (v (B 0)) (v E)=0) (eq : dot q (v E)=0)
    (fa : ∀ i,dot (v (A 0)) (f i)=0) (fb : ∀ i,dot (v (B 0)) (f i)=0) (fq : ∀ i,dot q (f i)=0)
    (yp : 0<dot (v E) (v E))
    (ant : ∃ a b:R,0<a ∧ 0<b ∧ ∀ j,a*p j+b*q j=0) :
    let hw := frame.2.2.2.2.2.2.2.1
    normalizedPhysicalPairPacket W hw (fun t i=>Z t (A i)) s α w (v (A 0)) p →
    normalizedPhysicalPairPacket W hw (fun t i=>Z t (B i)) s β u (v (B 0)) q →
    EighthPhysicalExteriorRates W hw W0 Z s K A B E α β w u v p q 0 0 →
    (let d := fun t=>compactSiteWeight (fun _ : Fin 1=>Z t E) 0
     RealConverges d 0 ∧ ∀ j,RealConverges (fun t=>d t*Z t E j) (v E j)) →

    ∃ τ : Nat→Nat,AwgnBisection.StrictSteps τ ∧ ∃ θ : Nat→Fin 5→R,
      (∀ t i,0≤θ t i) ∧ (∀ t,finSum (θ t)=1) ∧
      HasTargetDotEdges (k+1) (fun t=>Fin.cases
        (coordinates (fun i=>Z (τ t) (exteriorSites A B E i)) (θ t)) (fun i=>Z (τ t) (F i))) := by
  intro hw PA PB rates anchor
  let d := fun t=>compactSiteWeight (fun _ : Fin 1=>Z t E) 0
  obtain ⟨c,cp,dp,J,Θ,Γ,lam,mu,mix,ratio,ms,boxA,boxB,bal,UY,gauge⟩ :=
    eighth_exterior_antipodal_dual_merge_with_singleton_score_and_rate W W0 Z o good A B E F f ag bg eg ab ae be
      coverage fl s w u K H Q C G K0 frame α β sp sL am bm wp up wl ul v p q qp AB ant PA PB rates
  let M := fun t j=>coordinates (fun i=>Z (t+J) (A i)) (Θ t) j+coordinates (fun i=>Z (t+J) (B i)) (Γ t) j
  let P := fun t=>orthogonalResidual (W (t+J)) (hw (t+J)) (M t)
  let X := fun t (_ : Fin 1)=>P t
  obtain ⟨τ,ts,ω,v0,box,ωL,vL,mass,_,_⟩ := simultaneous_compact_mixed_scale X
  let σ := fun t=>τ t+J
  have L (g : Nat→R) (a : R) (h : RealConverges g a) := limit_along_strict_steps g a h τ ts
  have S (g : Nat→R) (a : R) (h : RealConverges g a) := convergence_after_common_tail g a h J
  have LS (g : Nat→R) (a : R) (h : RealConverges g a) := L _ _ (S g a h)
  have Y' := relative_score_tail_with_raw_residual_receiver (fun t=>W (t+J)) (fun t=>hw (t+J))
    M (fun t=>Z (t+J) E) K UY
  have along (a b : Nat→R) (H : RelativeScoreTail a b K) :
      RelativeScoreTail (fun t=>a (τ t)) (fun t=>b (τ t)) K := by
    obtain ⟨cap,r,A,r0,A0,rL,AL,B⟩ := H
    exact ⟨fun t=>cap (τ t),fun t=>r (τ t),fun t=>A (τ t),fun t=>r0 (τ t),fun t=>A0 (τ t),
      L _ _ rL,L _ _ AL,fun t=>B (τ t)⟩
  let e : Fin 3→Fin (n+4)→R := Fin.cases (v (A 0)) (Fin.cases (v (B 0)) (fun _ : Fin 1=>q))
  have eW (i : Fin 3) j : dot (W0 j) (e i)=0 :=
    Fin.cases (rates.orthOwned.1 j) (fun i=>Fin.cases (rates.orthOwned.2 j) (fun _=>qn j) i) i
  have ep i : 0<dot (e i) (e i) :=
    Fin.cases rates.ownedNonzero.1 (fun i=>Fin.cases rates.ownedNonzero.2 (fun _=>qp) i) i
  have oq := rates.orthLimits q (Or.inr (Or.inl rfl))
  have ez i j (nE : i≠j) : dot (e i) (e j)=0 := by
    revert nE
    refine Fin.cases ?_ (fun i=>Fin.cases ?_ (fun i=>?_) i) i
    · refine Fin.cases (fun N=>False.elim (N rfl)) (fun j=>Fin.cases (fun _=>AB) (fun _ _=>oq.1) j) j
    · refine Fin.cases (fun _=>(dot_comm _ _).trans AB)
        (fun j=>Fin.cases (fun N=>False.elim (N rfl)) (fun _ _=>oq.2) j) j
    · refine Fin.cases (fun _=>(dot_comm _ _).trans oq.1)
        (fun j=>Fin.cases (fun _=>(dot_comm _ _).trans oq.2)
          (fun j N=>False.elim (N (congrArg (fun k : Fin 1=>k.succ.succ) (Subsingleton.elim i j)))) j) j
  have Wi : CoordinateIndependent W0 := AwgnFieldProjection.orthogonal_independent _
    (fun i=>by rw [rates.orthRows.1];grind only) rates.orthRows.2
  have ei : CoordinateIndependent e := AwgnFieldProjection.orthogonal_independent _
    (fun i h=>by have E:=ep i;grind only) ez
  let Head : Fin (n+3)→Fin (n+4)→R := AwgnFieldProjection.joinVectors W0 e
  have Hi : CoordinateIndependent Head := AwgnFieldProjection.independent_orthogonal_join W0 e Wi ei
    (fun i j=>eW j i)
  have joinNorm (u : Fin (n+4)→R) (wu : ∀ i,dot (W0 i) u=0) (eu : ∀ i,dot (e i) u=0) :
      ∀ i,dot (Head i) u=0 := by
    intro i
    refine Fin.addCases (m:=n) (n:=3) (motive:=fun i=>dot (Head i) u=0) ?_ ?_ i
    · intro j;simpa only [Head,AwgnFieldProjection.joinVectors,Fin.addCases_left] using wu j
    · intro j;simpa only [Head,AwgnFieldProjection.joinVectors,Fin.addCases_right] using eu j
  have yn' := joinNorm (v E) yn (fun i=>Fin.cases eA (fun j=>Fin.cases eB (fun _=>eq) j) i)
  have fn' i := joinNorm (f i) (f0 i) (fun j=>Fin.cases (fa i) (fun l=>Fin.cases (fb i) (fun _=>fq i) l) j)
  have zRate : RealConverges (fun t=>s t/d t) 0 := by
    have E' : (fun t=>s t/d t)=(fun t=>s t*centroidRawProfile (Z t E)) := by
      funext t
      have H := compact_weight_profile_mass (fun _ : Fin 1=>Z t E) 0
      change d t*centroidRawProfile (Z t E)=1 at H
      have J := AwgnFieldToolkit.div_mul_cancel (a:=s t)
        (show d t≠0 by have h := compact_weight_positive (fun _ : Fin 1=>Z t E) 0;change 0<d t at h;grind only)
      grind only
    rw [E']
    exact frame.1 _ eg
  have σs : AwgnBisection.StrictSteps σ := fun t=>Nat.add_lt_add_right (ts t) J
  have geIndex t : t≤σ t := by
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      have E := σs t
      omega
  have frame' := physical_mixed_frame_along_strict_steps
    (fun t=>Z (t+J)) (fun t=>W (t+J)) o good (fun t=>s (t+J)) K H Q C G τ ts
    (physical_mixed_frame_tail_shift Z W o good s K H Q C G J frame)
  have rawCap t i : dot (Z (σ t) E) (Z (σ t) (F i))≤K :=
    frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (σ t) _ _ eg (fg i)
      (Ne.symm (by simpa only [exteriorSites_D] using fd i exteriorSiteD))
  by_cases Hω : ¬0<ω 0
  · have ωz : ω 0=0 := by have H:=(box 0).1;grind only
    let κ := fun t=>compactSiteWeight (X (τ t)) 0
    have κL : RealConverges κ 0 := by simpa only [ωz] using ωL 0
    let x := v0 0
    have xP : 0<dot x x := centroid_heavy_self_positive _ (by simpa only [ωz,AwgnFieldToolkit.zero_add] using mass 0)
    have xL : ∀ j,RealConverges (fun t=>κ t*P (τ t) j) (x j) := vL 0
    have xW i : dot (W0 i) x=0 := by
      have H := limit_dot _ _ _ _ (fun j=>LS _ _ (WL i j)) xL
      have E' : (fun t=>dot (W (σ t) i) (fun j=>κ t*P (τ t) j))=(fun _=>0) := by
        funext t
        rw [dot_scale_right_real,show dot (W (σ t) i) (P (τ t))=0 from orthogonal_residual_spec _ _ _ i,
          AwgnFieldToolkit.mul_zero]
      rw [E'] at H
      exact limit_unique _ _ _ H (limit_const 0)
    have xe i : dot (e i) x=0 := by
      have H := limit_dot _ _ _ _ (fun j=>limit_const (e i j)) xL
      have E' : (fun t=>dot (e i) (fun j=>κ t*P (τ t) j))=(fun _=>0) := by
        funext t
        rw [dot_scale_right_real,show dot (e i) (P (τ t))=0 from bal (τ t) i,AwgnFieldToolkit.mul_zero]
      rw [E'] at H
      exact limit_unique _ _ _ H (limit_const 0)
    obtain ⟨c2,cp2,op2,_⟩ := divergent_merged_macro_singleton_opposition Head Hi
      (fun t=>M (τ t)) (fun t=>P (τ t)) (fun t=>Z (σ t) E) x (v E) κ (fun t=>d (σ t)) K
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
      κL (LS _ _ anchor.1) xL (fun j=>LS _ _ (anchor.2 j)) (joinNorm x xW xe) yn' xP yp (along _ _ Y')
    have PA' : normalizedPhysicalPairPacket (fun t=>W (σ t)) (fun t=>hw (σ t))
        (fun t i=>Z (σ t) (A i)) (fun t=>s (σ t)) (fun t=>α (σ t)) (fun t=>w (σ t)) (v (A 0)) p := by
      obtain ⟨ap,pL,sc,ar,δ,δp,δL,δB⟩ := PA
      refine ⟨fun t=>ap (σ t),fun j=>LS _ _ (pL j),LS _ _ sc,fun i=>LS _ _ (ar i),
        fun t=>δ (σ t),fun t=>δp (σ t),fun j=>LS _ _ (δL j),fun i=>?_⟩
      obtain ⟨N,B⟩ := δB i
      refine ⟨N,fun t ht=>B _ (Nat.le_trans ht (geIndex t))⟩
    have PB' : normalizedPhysicalPairPacket (fun t=>W (σ t)) (fun t=>hw (σ t))
        (fun t i=>Z (σ t) (B i)) (fun t=>s (σ t)) (fun t=>β (σ t)) (fun t=>u (σ t)) (v (B 0)) q := by
      obtain ⟨ap,pL,sc,ar,δ,δp,δL,δB⟩ := PB
      refine ⟨fun t=>ap (σ t),fun j=>LS _ _ (pL j),LS _ _ sc,fun i=>LS _ _ (ar i),
        fun t=>δ (σ t),fun t=>δp (σ t),fun j=>LS _ _ (δL j),fun i=>?_⟩
      obtain ⟨N,B⟩ := δB i
      refine ⟨N,fun t ht=>B _ (Nat.le_trans ht (geIndex t))⟩
    let RS := fun (g : Nat→R) (a : R) (h : RealConverges g a)=>LS g a h
    have rates' : EighthPhysicalExteriorRates (fun t=>W (σ t)) (fun t=>hw (σ t)) W0
        (fun t=>Z (σ t)) (fun t=>s (σ t)) K A B E (fun t=>α (σ t)) (fun t=>β (σ t)) (fun t=>w (σ t))
        (fun t=>u (σ t)) v p q 0 0 := by
      refine ⟨rates.orthRows,rates.orthOwned,rates.ownedNonzero,rates.orthLimits,?_,?_,?_,?_,?_,?_⟩
      · obtain ⟨LA,LA0,NA,L⟩ := rates.shrinkA
        exact ⟨fun t=>LA (σ t),fun t=>LA0 _,fun t=>NA _,RS _ _ L⟩
      · obtain ⟨LB,LB0,NB,L⟩ := rates.shrinkB
        exact ⟨fun t=>LB (σ t),fun t=>LB0 _,fun t=>NB _,RS _ _ L⟩
      · dsimp only;intro h;obtain ⟨X,Y,Z⟩:=rates.fullA h
        exact ⟨fun j=>RS _ _ (X j),fun i j=>RS _ _ (Y i j),fun i=>RS _ _ (Z i)⟩
      · dsimp only;intro h;obtain ⟨X,Y,Z⟩:=rates.fullB h
        exact ⟨fun j=>RS _ _ (X j),fun i j=>RS _ _ (Y i j),fun i=>RS _ _ (Z i)⟩
      · exact fun j=>RS _ _ (rates.fullD j)
      · have wu : RealConverges (fun t=>w t*u t) 0 := by
          simpa only [AwgnFieldToolkit.zero_mul] using limit_mul _ _ _ _ wl ul
        exact ⟨fun _=>RS _ _ (rates.cross.1 wu),RS _ _ rates.cross.2.1,RS _ _ rates.cross.2.2⟩
    have cov (i : Fin n) (H : ∀ j,o i≠exteriorSites A B E j) : ∃ j,o i=F j :=
      coverage i (fun j=>by simpa only [exteriorSites_A] using H (exteriorSiteA j))
        (fun j=>by simpa only [exteriorSites_B] using H (exteriorSiteB j))
        (by simpa only [exteriorSites_D] using H exteriorSiteD)
    obtain ⟨J2,θ2,θp,θm,raw⟩ := eighth_divergent_dual_physical_close
      (fun t=>W (σ t)) W0 (fun i j=>RS _ _ (WL i j)) (fun t=>Z (σ t)) o good A B E ag bg eg inj F f fg fd cov
      (fun i j=>RS _ _ (fl i j)) (fun t=>s (σ t)) (fun t=>w (σ t)) (fun t=>u (σ t)) κ (fun t=>d (σ t))
      (fun t=>lam (τ t)) (fun t=>mu (τ t)) K H Q C G K0 frame'
      (fun t=>α (σ t)) (fun t=>β (σ t)) (fun t=>Θ (τ t)) (fun t=>Γ (τ t))
      (fun t=>sp _) (RS _ _ sL) (fun t=>am _) (fun t=>bm _) (fun t=>wp _) (fun t=>up _)
      (fun _=>compact_weight_positive _ _) (fun _=>compact_weight_positive _ _)
      (RS _ _ wl) (RS _ _ ul) κL (RS _ _ anchor.1) (fun t=>mix _) (fun t=>(ms _).1) (fun t=>(ms _).2)
      (fun t=>boxA _) (fun t=>boxB _) v p q x Wi rates.orthOwned.1 rates.orthOwned.2 qn yn
      rates.ownedNonzero.1 rates.ownedNonzero.2 qp yp xP AB oq.1 oq.2 eA eB eq c c2 cp cp2
      (L _ _ ratio) op2 PA' PB' rates' (fun j=>L _ _ (gauge j)) xL
      (fun j=>RS _ _ (rates.fullD j)) (RS _ _ zRate) (along _ _ UY)
    let σ2 := fun t=>σ (t+J2)
    have s2 : AwgnBisection.StrictSteps σ2 := by
      intro t
      change σ (t+J2)<σ (t+1+J2)
      have E : t+1+J2=t+J2+1 := by omega
      rw [E]; exact σs (t+J2)
    refine ⟨σ2,s2,θ2,fun t i=>le_of_lt (θp t i),θm,?_⟩
    have sh (g : Nat→R) (a : R) (h : RealConverges g a) := convergence_after_common_tail g a h J2
    exact zero_scored_merged_macro_singleton_polar_clique Head Hi
      (fun t=>coordinates (fun j=>Z (σ2 t) (exteriorSites A B E j)) (θ2 t))
      (fun t=>Z (σ2 t) E) (fun t i=>Z (σ2 t) (F i)) (v E) f (fun t=>d (σ2 t)) K
      (fun _=>le_of_lt (compact_weight_positive _ _)) (sh _ _ (RS _ _ anchor.1))
      (fun j=>sh _ _ (RS _ _ (anchor.2 j))) (fun i j=>sh _ _ (RS _ _ (fl i j)))
      yn' fn' yp raw (fun t i=>rawCap (t+J2) i)
  have Hω : 0<ω 0 := Classical.byContradiction Hω
  let x := fun j=>v0 0 j/(ω 0)
  have xL j : RealConverges (fun t=>P (τ t) j) (x j) :=
    recovery_limit_when_weight_positive _ _ _ _ Hω (ωL 0) (vL 0 j)
  have xW i : dot (W0 i) x=0 := by
    have T := limit_dot _ _ _ _ (fun j=>LS _ _ (WL i j)) xL
    have E' : (fun t=>dot (W (σ t) i) (P (τ t)))=(fun _=>0) :=
      funext (fun t=>orthogonal_residual_spec _ _ _ i)
    rw [E'] at T
    exact limit_unique _ _ _ T (limit_const 0)
  have xe i : dot (e i) x=0 := by
    have T := limit_dot _ _ _ _ (fun j=>limit_const (e i j)) xL
    have E' : (fun t=>dot (e i) (P (τ t)))=(fun _=>0) := funext (fun t=>bal (τ t) i)
    rw [E'] at T
    exact limit_unique _ _ _ T (limit_const 0)
  have gs := bounded_projected_source_singleton_scaled_deficit (fun t=>M (τ t)) (fun t=>Z (σ t) E)
    (fun t=>P (τ t)) (fun t=>orthogonalResidual (W (σ t)) (hw (σ t)) (Z (σ t) E))
    (fun t=>s (σ t)) (fun t=>d (σ t)) K x (v E) (fun t=>le_of_lt (sp (σ t)))
    (fun _=>compact_weight_positive _ _) (LS _ _ sL) (LS _ _ zRate) xL
    (fun j=>LS _ _ (rates.fullD j)) (along _ _ UY)
  have wu : RealConverges (fun t=>w t*u t) 0 := by
    simpa only [AwgnFieldToolkit.zero_mul] using limit_mul _ _ _ _ wl ul
  obtain ⟨LA,LA0,NA,lab⟩ := rates.shrinkA
  obtain ⟨LB,LB0,NB,lbb⟩ := rates.shrinkB
  have UF := eighth_exterior_dual_finite_raw_relative (fun t=>W (σ t)) W0
    (fun i j=>LS _ _ (WL i j)) (fun t=>Z (σ t)) o good A B E F f fg fd
    ag bg eg ab ae be coverage (fun i j=>LS _ _ (fl i j)) (fun t=>s (σ t)) (fun t=>w (σ t)) (fun t=>u (σ t))
    K H Q C G K0 frame' (fun t=>α (σ t)) (fun t=>β (σ t)) (fun t=>Θ (τ t)) (fun t=>Γ (τ t))
    (fun t=>lam (τ t)) (fun t=>mu (τ t)) (fun t=>LA (σ t)) (fun t=>LB (σ t))
    (fun t=>sp _) (LS _ _ sL) (fun t=>PA.1 _) (fun t=>PB.1 _) (fun t=>am _) (fun t=>bm _)
    (fun t=>wp _) (fun t=>up _) (LS _ _ wl) (LS _ _ ul) (fun t=>mix _)
    (fun t=>(ms _).1) (fun t=>(ms _).2) (fun t=>boxA _) (fun t=>boxB _) c cp
    (fun t=>LA0 _) (fun t=>LB0 _) (fun t=>NA _) (fun t=>NB _)
    (fun i=>LS _ _ (PA.2.2.2.1 i)) (fun i=>LS _ _ (PB.2.2.2.1 i))
    (LS _ _ lab) (LS _ _ lbb) (L _ _ ratio)
    ⟨_,LS _ _ (rates.cross.1 wu)⟩ ⟨_,LS _ _ rates.cross.2.1⟩ ⟨_,LS _ _ rates.cross.2.2⟩ gs
  let θ := fun t=>exteriorSites (Θ (τ t)) (Γ (τ t)) (0:R)
  have ceq t : coordinates (fun i=>Z (σ t) (exteriorSites A B E i)) (θ t)=M (τ t) := by
    have E' : (fun i=>Z (σ t) (exteriorSites A B E i))=
        exteriorSites (fun i=>Z (σ t) (A i)) (fun i=>Z (σ t) (B i)) (Z (σ t) E) := by
      funext i
      refine exterior_sites_cases (fun i=>Z (σ t) (exteriorSites A B E i)=
        exteriorSites (fun i=>Z (σ t) (A i)) (fun i=>Z (σ t) (B i)) (Z (σ t) E) i)
        (fun i=>?_) (fun i=>?_) ?_ i <;> simp only [exteriorSites_A,exteriorSites_B,exteriorSites_D]
    rw [E',show coordinates _ (θ t)=_ from exterior_sites_coordinates ..]
    simp only [M,σ,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero]
  refine ⟨σ,σs,θ,?_,?_,?_⟩
  · intro t
    refine exterior_sites_cases (fun i=>0≤θ t i) (fun i=>?_) (fun i=>?_) ?_
    · simpa only [θ,exteriorSites_A] using le_of_lt (boxA (τ t) i).1
    · simpa only [θ,exteriorSites_B] using le_of_lt (boxB (τ t) i).1
    · simp only [θ,exteriorSites_D];exact AwgnFieldToolkit.le_refl
  · intro t
    change finSum (exteriorSites (Θ (τ t)) (Γ (τ t)) 0)=1
    rw [exterior_sites_finSum,AwgnFieldToolkit.add_zero,(ms (τ t)).1,(ms (τ t)).2,(mix (τ t)).2.2]
  simp only [ceq]
  exact bounded_merged_macro_singleton_polar_clique Head Hi (fun t=>M (τ t)) (fun t=>P (τ t))
    (fun t=>Z (σ t) E) (fun t i=>Z (σ t) (F i)) x (v E) f (fun t=>d (σ t)) K
    (fun _=>le_of_lt (compact_weight_positive _ _)) (LS _ _ anchor.1) xL
    (fun j=>LS _ _ (anchor.2 j)) (fun i j=>LS _ _ (fl i j))
    (joinNorm x xW xe) yn' fn' yp (along _ _ Y') UF rawCap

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
