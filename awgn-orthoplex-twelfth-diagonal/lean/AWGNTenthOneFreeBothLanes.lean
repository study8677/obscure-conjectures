import AWGNTenthOneFreeReplaceLane

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

theorem singleton_pair_regular_site_origin {m : Nat} (A : Fin 2→CentroidBlock m)
    (d : CentroidBlock m) (k : Fin (2+1)) :
    (∃ j,pairRegularSites A (fun _ : Fin 1=>d) k=A j) ∨ pairRegularSites A (fun _ : Fin 1=>d) k=d :=
  Fin.addCases (motive:=fun k=>(∃ j,pairRegularSites A (fun _ : Fin 1=>d) k=A j) ∨
    pairRegularSites A (fun _ : Fin 1=>d) k=d)
    (fun j=>Or.inl ⟨j,by simp only [pairRegularSites,Fin.addCases_left]⟩)
    (fun _=>Or.inr (by simp only [pairRegularSites,Fin.addCases_right])) k

theorem coefficient_positive_on_divergent_free_ray {d : Nat}
    (x g : Fin d→R) (c : R) (c0 : 0≤c)
    (xR : ∀ k,x k= -(c*g k)) (xM : (0:R)+coordSize x=1) : 0<c := by
  by_cases h : 0<c
  · exact h
  · have z : c=0 := by grind only
    have x0 : x=(fun _=>0) := funext (fun k=>by rw [xR,z];grind only)
    have C : coordSize (fun _ : Fin d=>(0:R))=0 := by simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero]
    rw [x0,C] at xM
    grind only

set_option maxHeartbeats 26000000 in
theorem TwoPairsThreeRegularDivergentPacket.one_free_both_lanes_target {m n f : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+5)→R}
    {L : TwoPairsThreeRegularLabels base ω v} {F : Fin f→CentroidBlock m} {y : Fin f→Fin (n+5)→R}
    {Z : Nat→CentroidBlock m→Fin (n+5)→R} {s : Nat→R} {K : R}
    (P : TwoPairsThreeRegularDivergentPacket base ω v L F y Z s K)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (sL : RealConverges s 0)
    (mass : ∀ D∈base,ω D+coordSize (v D)=1) (fg : ∀ k,F k∈base)
    (fa : ∀ k r j,F k≠L.A r j) (df : ∀ j k,L.D j≠F k)
    (both : ∀ r,(P.pk r).weight=0)
    (i j l : Fin 3) (ij : i≠j) (il : i≠l) (jl : j≠l)
    (ip : 0<P.b (Fin.castAdd f (0:Fin 2)) i) (jp : 0<P.b (Fin.castAdd f (1:Fin 2)) j)
    (iz : ∀ k,k≠i→P.b (Fin.castAdd f (0:Fin 2)) k=0)
    (jz : ∀ k,k≠j→P.b (Fin.castAdd f (1:Fin 2)) k=0) :
    Nonempty (TwoMacroTargetWitness base Z F) := by
  classical
  let c0 := P.b (Fin.castAdd f (0:Fin 2)) i
  let c1 := P.b (Fin.castAdd f (1:Fin 2)) j
  let G := fun a=>v (L.D a)
  have n01 : (0:Fin 2)≠1 := by decide
  have n10 := Ne.symm n01
  obtain ⟨off,rep0,rep1,yR,geom⟩ := P.one_free_guard_geometry sp both fg fa df i j l ij il jl ip jp iz jz
  have singleton (p : Fin 3) (c : R) : coordinates (fun _ : Fin 1=>G p) (fun _=>c)=(fun t=>c*G p t) := by
    funext t
    simp only [AwgnFieldProjection.coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
  have prep0 : (P.pk 0).val=(fun t=> -(coordinates (fun _ : Fin 1=>v (L.D i)) (fun _=>c0) t)) := by
    rw [show (fun _ : Fin 1=>v (L.D i))=(fun _=>G i) from rfl,singleton];exact rep0
  obtain ⟨H0,a0,b0,p0,A0⟩ := P.initial_subset_prepared_macro K0 sp 0 sL mass (both 0)
    (fun _ : Fin 1=>i) (fun _ _ _=>Subsingleton.elim _ _) (by omega)
    (fun a ne _=>off a i (fun h=>ne 0 h.symm)) (fun _=>c0) (fun _=>ip) prep0
  have h0 k : H0.pick k=i := by
    have h := p0 (Fin.cast b0 k)
    simpa only [show Fin.cast b0.symm (Fin.cast b0 k)=k from Fin.ext rfl] using h
  have I0 : ∃ k,H0.pick k=i := ⟨Fin.cast b0.symm 0,h0 _⟩
  have J0 k : H0.pick k≠j := fun h=>ij ((h0 k).symm.trans h)
  have L0 k : H0.pick k≠l := fun h=>il ((h0 k).symm.trans h)
  obtain ⟨σ,ss,A,x,C,wL,xL,xG,xM,xR⟩ := P.compact_historical_free_guard_lane sp 0 1 n01 (both 1) H0 i j l
    I0 J0 L0 c1 jp (congrFun rep1) geom
  let ρ := fun t=>H0.ρ (σ t)
  have rs : StrictSteps ρ := strict_steps_compose_sequences H0.ρ σ H0.ps ss
  let Pρ := P.along ρ rs
  have prep1 : (Pρ.pk 1).val=(fun t=> -(coordinates (fun _ : Fin 1=>v (L.D j)) (fun _=>c1) t)) := by
    rw [show (fun _ : Fin 1=>v (L.D j))=(fun _=>G j) from rfl,singleton];exact rep1
  obtain ⟨H1,a1,b1,p1,A1⟩ := Pρ.initial_subset_prepared_macro K0 (fun t=>sp (ρ t)) 1
    (limit_along_strict_steps _ _ sL ρ rs) mass (both 1)
    (fun _ : Fin 1=>j) (fun _ _ _=>Subsingleton.elim _ _) (by omega)
    (fun a ne _=>off a j (fun h=>ne 0 h.symm)) (fun _=>c1) (fun _=>jp) prep1
  have h1 k : H1.pick k=j := by
    have h := p1 (Fin.cast b1 k)
    simpa only [show Fin.cast b1.symm (Fin.cast b1 k)=k from Fin.ext rfl] using h
  have I1 : ∃ k,H1.pick k=j := ⟨Fin.cast b1.symm 0,h1 _⟩
  have J1 k : H1.pick k≠i := fun h=>ij (h.symm.trans (h1 k))
  have L1 k : H1.pick k≠l := fun h=>jl ((h1 k).symm.trans h)
  obtain ⟨τ,ts,B,z,D,qL,zL,zG,zM,zR⟩ := Pρ.compact_historical_free_guard_lane (fun t=>sp (ρ t)) 1 0 n10 (both 0)
    H1 j i l I1 J1 L1 c0 ip (congrFun rep0) (fun x n a yi xi lp=>geom x n a xi yi lp)
  let μ := fun t=>H1.ρ (τ t)
  have ms : StrictSteps μ := strict_steps_compose_sequences H1.ρ τ H1.ps ts
  let ξ := fun t=>ρ (μ t)
  have xs : StrictSteps ξ := strict_steps_compose_sequences ρ μ rs ms
  let σ' := fun t=>σ (μ t)
  have s's : StrictSteps σ' := strict_steps_compose_sequences σ μ ss ms
  let D0 := C.along μ ms
  let α := fun t=>H0.α (σ' t)
  let β := fun t=>H1.α (τ t)
  let U := fun t=>coordinates (fun k=>Z (ξ t) (H0.A k)) (α t)
  let V := fun t=>coordinates (fun k=>Z (ξ t) (H1.A k)) (β t)
  let Xp := fun t=>orthogonalResidual (fun k=>P.W (ξ t) (D0.p k)) (D0.hp t) (U t)
  let Zp := fun t=>orthogonalResidual (fun k=>P.W (ξ t) (D.p k)) (D.hp t) (V t)
  let w := fun t=>compactSiteWeight (fun _ : Fin 1=>Xp t) 0
  let q := fun t=>compactSiteWeight (fun _ : Fin 1=>Zp t) 0
  have w0 t : 0≤w t := le_of_lt (compact_weight_positive _ _)
  have q0 t : 0≤q t := le_of_lt (compact_weight_positive _ _)
  have wLc : RealConverges w A := limit_along_strict_steps _ _ wL μ ms
  have qLc : RealConverges q B := qL
  have xLc k : RealConverges (fun t=>w t*Xp t k) (x k) := limit_along_strict_steps _ _ (xL k) μ ms
  have zLc k : RealConverges (fun t=>q t*Zp t k) (z k) := zL k
  have Apos : 0≤A := limit_preserves_le _ _ _ _ (limit_const 0) wLc ⟨0,fun t _=>w0 t⟩
  have Bpos : 0≤B := limit_preserves_le _ _ _ _ (limit_const 0) qLc ⟨0,fun t _=>q0 t⟩
  have origin0 k : (∃ u,H0.A k=L.A 0 u) ∨ H0.A k=L.D i := by
    have h := A0 (Fin.cast a0 k)
    have E : H0.A k=pairRegularSites (L.A 0) (fun _ : Fin 1=>L.D i) (Fin.cast a0 k) := by
      simpa only [show Fin.cast a0.symm (Fin.cast a0 k)=k from Fin.ext rfl] using h
    rw [E];exact singleton_pair_regular_site_origin _ _ _
  have origin1 k : (∃ u,H1.A k=L.A 1 u) ∨ H1.A k=L.D j := by
    have h := A1 (Fin.cast a1 k)
    have E : H1.A k=pairRegularSites (L.A 1) (fun _ : Fin 1=>L.D j) (Fin.cast a1 k) := by
      simpa only [show Fin.cast a1.symm (Fin.cast a1 k)=k from Fin.ext rfl] using h
    rw [E];exact singleton_pair_regular_site_origin _ _ _
  have ba k : ∀ u,H1.A k≠H0.A u := by
    rcases origin1 k with ⟨j',h⟩|h
    · rw [h];exact H0.dis _ (L.aa 1 0 n10 j') (fun u h=>L.ad (H0.pick u) 1 j' h.symm)
    · rw [h];exact H0.dis _ (L.ad j 0) (fun u h=>J0 u (L.di h).symm)
  have free0 k : H0.A k≠L.D l := by
    rcases origin0 k with ⟨j',h⟩|h
    · rw [h];exact Ne.symm (L.ad l 0 j')
    · rw [h];exact fun e=>il (L.di e)
  have free1 k : H1.A k≠L.D l := by
    rcases origin1 k with ⟨j',h⟩|h
    · rw [h];exact Ne.symm (L.ad l 1 j')
    · rw [h];exact fun e=>jl (L.di e)
  have fA k : ∀ u,F k≠H0.A u := H0.dis _ (fa k 0) (fun u=>Ne.symm (df (H0.pick u) k))
  have fB k : ∀ u,F k≠H1.A u := H1.dis _ (fa k 1) (fun u=>Ne.symm (df (H1.pick u) k))
  have fL k : F k≠L.D l := Ne.symm (df l k)
  have β0 t k : 0≤β t k := le_of_lt (H1.ap (τ t) k)
  have α0 t k : 0≤α t k := le_of_lt (H0.ap (σ' t) k)
  have β1 t : finSum (β t)=1 := H1.am (τ t)
  have α1 t : finSum (α t)=1 := H0.am (σ' t)
  have cross : RelativeScoreTail (fun t=>dot (U t) (V t)) (fun t=>dot (Xp t) (Zp t)) K :=
    two_prepared_blocks_relative_score (fun t=>P.W (ξ t)) (fun t=>Z (ξ t)) P.o (fun D=>D∈base)
      (fun t=>s (ξ t)) (fun t=>sp (ξ t)) K P.Sa H0.A H1.A H1.ag ba α β β0 β1 D0 D
  obtain ⟨a,an,xe⟩ := xR
  obtain ⟨b,bn,ze⟩ := zR
  have posEither := same_ray_compact_lanes_not_both_divergent (G l) x z (L.dp l) a b an bn xe ze
    Xp Zp w q (fun t=>dot (U t) (V t)) K A B w0 q0 Apos Bpos wLc qLc xLc zLc xM zM cross
  have xOrd (h : 0<A) k : RealConverges (fun t=>Xp t k) (x k/A) :=
    recovery_limit_when_weight_positive _ _ _ _ h wLc (xLc k)
  have zOrd (h : 0<B) k : RealConverges (fun t=>Zp t k) (z k/B) :=
    recovery_limit_when_weight_positive _ _ _ _ h qLc (zLc k)
  by_cases pa : 0<A
  · by_cases pb : 0<B
    · have E := two_prepared_common_ray_targets (fun t=>P.W (ξ t)) (fun t=>Z (ξ t)) P.o
        (fun D=>D∈base) (fun t=>s (ξ t)) K P.Sa (fun t=>sp (ξ t)) H0.A H1.A F H1.ag fg ba fA fB
        α β β0 β1 D0 D (G l) (le_of_lt (L.dp l)) (fun k=>x k/A) (fun k=>z k/B) y
        (ray_divided_by_positive_scale _ _ _ pa ⟨a,an,xe⟩) (ray_divided_by_positive_scale _ _ _ pb ⟨b,bn,ze⟩)
        yR (xOrd pa) (zOrd pb) (fun u k=>limit_along_strict_steps _ _ (P.yf u k) ξ xs)
      exact ⟨⟨ξ,xs,H0.a,H1.a,H0.A,H1.A,H0.apos,H1.apos,H0.ag,H1.ag,ba,fA,fB,α,β,α0,β0,α1,β1,E⟩⟩
    · have Bz : B=0 := by grind only
      have zMass : (0:R)+coordSize z=1 := by rwa [Bz] at zM
      have bP := coefficient_positive_on_divergent_free_ray z (G l) b bn ze zMass
      have result := Pρ.replace_divergent_free_guard_lane K0 (fun t=>sp (ρ t)) 1 0 n10 (both 0)
        H1 τ ts j i l (Ne.symm ij) jl il I1 J1 L1 b c0 bP ip (congrFun rep0) D
        H0.A H0.apos H0.ag (fun k u=>Ne.symm (ba u k)) free0 fg fB fL fA α α0 α1 D0 (fun k=>x k/A)
        (ray_divided_by_positive_scale _ _ _ pa ⟨a,an,xe⟩) yR
        (Bz ▸ qLc) (fun k=>by
          change RealConverges (fun t=>q t*Zp t k) (-(b*G l k))
          rw [←ze k]
          exact zLc k) (fun k=>by
          change RealConverges (fun t=>q t*orthogonalResidual (Pρ.W (μ t))
            (Pρ.frame.2.2.2.2.2.2.2.1 (μ t)) (V t) k) (-(b*G l k))
          rw [←ze k]
          exact zG k) (xOrd pa)
      obtain ⟨res⟩ := result
      exact ⟨res.unbase ρ rs⟩
  · have pb : 0<B := posEither.resolve_left pa
    have Az : A=0 := by grind only
    have xMass : (0:R)+coordSize x=1 := by rwa [Az] at xM
    have aP := coefficient_positive_on_divergent_free_ray x (G l) a an xe xMass
    exact P.replace_divergent_free_guard_lane K0 sp 0 1 n01 (both 1)
      H0 σ' s's i j l ij il jl I0 J0 L0 a c1 aP jp (congrFun rep1) D0
      H1.A H1.apos H1.ag ba free1 fg fA fL fB β β0 β1 D (fun k=>z k/B)
      (ray_divided_by_positive_scale _ _ _ pb ⟨b,bn,ze⟩) yR
      (Az ▸ wLc) (fun k=>by
        change RealConverges (fun t=>w t*Xp t k) (-(a*G l k))
        rw [←xe k]
        exact xLc k)
      (fun k=>by
        change RealConverges (fun t=>w t*orthogonalResidual (P.W (ξ t))
          (P.frame.2.2.2.2.2.2.2.1 (ξ t)) (U t) k) (-(a*G l k))
        rw [←xe k]
        exact limit_along_strict_steps _ _ (xG k) μ ms) (zOrd pb)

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
