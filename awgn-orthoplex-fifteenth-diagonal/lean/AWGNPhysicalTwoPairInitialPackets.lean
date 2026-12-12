import AWGNPhysicalPairInitialPacket

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_pos div_mul_cancel le_trans mul_le_mul_of_nonneg_left)
open AwgnBisection (StrictSteps)



namespace PhysicalPairInitialPacket

variable {m n d : Nat} {W : Nat→Fin n→Fin d→R} {W0 : Fin n→Fin d→R}
  {o : Fin n→CentroidBlock m} {A B : Fin 2→CentroidBlock m}
  {Z : Nat→CentroidBlock m→Fin d→R} {good : CentroidBlock m→Prop}
  {s : Nat→R} {K S : R} {v : CentroidBlock m→Fin d→R}

noncomputable def rawMean (a : PhysicalPairInitialPacket W W0 o A Z good s K S v) (t : Nat) : Fin d→R :=
  coordinates (fun j=>Z t (A j)) (a.alpha t)

noncomputable def projected (a : PhysicalPairInitialPacket W W0 o A Z good s K S v) (t : Nat) : Fin d→R :=
  orthogonalResidual (fun j=>W t (a.p j)) (a.ind t) (a.rawMean t)

noncomputable def weight (a : PhysicalPairInitialPacket W W0 o A Z good s K S v) (t : Nat) : R :=
  compactSiteWeight (fun _ : Fin 1=>a.projected t) 0

noncomputable def along (a : PhysicalPairInitialPacket W W0 o A Z good s K S v)
    (h : Nat→Nat) (hs : StrictSteps h) :
    PhysicalPairInitialPacket (fun t=>W (h t)) W0 o A (fun t=>Z (h t)) good (fun t=>s (h t)) K S v :=
  ⟨a.r,a.p,a.rho,a.labels,a.covers,a.inj,fun t=>a.ind (h t),fun t=>a.alpha (h t),fun t=>a.positive (h t),
    fun t=>a.mass (h t),fun t=>a.budget (h t),fun t=>a.budget0 (h t),fun t=>a.budget_dom (h t),
    limit_along_strict_steps _ _ a.budget_decay h hs,fun i=>limit_along_strict_steps _ _ (a.inverse_density i) h hs,
    fun t=>a.align (h t),fun j=>limit_along_strict_steps _ _ (a.align_limit j) h hs,fun t=>a.align_orth (h t),
    fun t=>a.err (h t),fun t=>a.err0 (h t),limit_along_strict_steps _ _ a.err_limit h hs,fun t=>a.external (h t),
    fun t=>a.axis (h t),fun t=>a.axis0 (h t),limit_along_strict_steps _ _ a.axis_limit h hs,
    fun t=>a.axis_external (h t),fun t=>a.coef (h t),fun t=>a.coef0 (h t),
    limit_along_strict_steps _ _ a.coef_limit h hs,fun t=>a.coef_bound (h t),a.L,a.q,a.L0,
    limit_along_strict_steps _ _ a.L_limit h hs,fun j=>limit_along_strict_steps _ _ (a.q_limit j) h hs,a.q_mass,a.q_normal,a.q_own⟩

theorem external_tail (a : PhysicalPairInitialPacket W W0 o A Z good s K S v)
    (D : CentroidBlock m) (goodD : good D) (dis : ∀ j,D≠A j) :
    RelativeScoreTail (fun t=>dot (a.rawMean t) (Z t D)) (fun t=>dot (a.projected t) (Z t D)) K := by
  refine ⟨fun t=>(a.external t D goodD dis).1,a.err,fun _=>0,a.err0,fun _=>AwgnFieldToolkit.le_refl,
    a.err_limit,limit_const 0,fun t=>?_⟩
  rw [AwgnFieldToolkit.add_zero]
  exact (a.external t D goodD dis).2

theorem cross_tail (a : PhysicalPairInitialPacket W W0 o A Z good s K S v)
    (b : PhysicalPairInitialPacket W W0 o B Z good s K S v)
    (bg : ∀ i,good (B i)) (ba : ∀ i j,B i≠A j) (s0 : ∀ t,0≤s t) :
    RelativeScoreTail (fun t=>dot (a.rawMean t) (b.rawMean t)) (fun t=>dot (a.projected t) (b.projected t)) K := by
  apply two_owner_external_cross_tail a.rawMean a.projected (fun t i=>Z t (B i)) b.alpha
    (fun t i=>le_of_lt (b.positive t i)) b.mass (fun t i=>W t (b.p i))
    (fun t=>projectionCoefficients (fun i=>W t (b.p i)) (b.ind t) (b.rawMean t)) b.rho
    K S a.err s a.axis b.coef a.err0 s0 a.axis0 b.coef0 a.err_limit a.axis_limit b.coef_limit
  · exact fun t i=>(a.external t _ (bg i) (ba i)).1
  · exact fun t i=>(a.external t _ (bg i) (ba i)).2
  · intro t i
    have H := a.axis_external t (b.p i) (fun j=>by rw [b.labels];exact ba _ _)
    rw [b.labels] at H
    rw [dot_comm]

    exact H
  · exact b.coef_bound

theorem external_heavy_polar (a : PhysicalPairInitialPacket W W0 o A Z good s K S v)
    (D : CentroidBlock m) (goodD : good D) (dis : ∀ j,D≠A j)
    (heavy : RealConverges (fun t=>rawCentroidInverse Z t D) 0)
    (limit : ∀ j,RealConverges (fun t=>rawCentroidInverse Z t D*Z t D j) (v D j)) :
    dot a.q (v D)≤0 :=
  compact_polar_from_relative_scores a.rawMean a.projected (fun t=>Z t D) a.weight
    (fun t=>rawCentroidInverse Z t D) a.err K a.L 0 a.q (v D)
    a.L_limit heavy (by rw [AwgnFieldToolkit.mul_zero])
    (fun t=>le_of_lt (compact_weight_positive _ _)) (fun t=>le_of_lt (compact_weight_positive _ _))
    a.err_limit a.q_limit limit (fun t=>(a.external t D goodD dis).1) (fun t=>(a.external t D goodD dis).2)

theorem external_opposite_orth (a : PhysicalPairInitialPacket W W0 o A Z good s K S v)
    (bg : ∀ i,good (B i)) (ba : ∀ i j,B i≠A j)
    (heavy : ∀ i,RealConverges (fun t=>rawCentroidInverse Z t (B i)) 0)
    (limit : ∀ i j,RealConverges (fun t=>rawCentroidInverse Z t (B i)*Z t (B i) j) (v (B i) j))
    (c : R) (cp : 0<c) (op : ∀ j,v (B 1) j= -(c*v (B 0) j)) :
    dot (v (B 0)) a.q=0 := by
  have A0 := a.external_heavy_polar _ (bg 0) (ba 0) (heavy 0) (limit 0)
  have A1 := a.external_heavy_polar _ (bg 1) (ba 1) (heavy 1) (limit 1)
  have E : v (B 1)=(fun j=>(-c)*v (B 0) j) := by funext j;rw [op];grind only
  rw [E,dot_scale_right_real] at A1
  rw [dot_comm]
  by_cases H : dot a.q (v (B 0))=0
  · exact H
  · have R := mul_pos cp (show 0< -(dot a.q (v (B 0))) by grind only)
    grind only

end PhysicalPairInitialPacket

set_option maxHeartbeats 3000000 in
theorem physical_two_opposite_pairs_initial_packets {m n d : Nat}
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (hW : ∀ t,CoordinateIndependent (W t)) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (o : Fin n→CentroidBlock m) (A : Fin 2→CentroidBlock m)
    (Z : Nat→CentroidBlock m→Fin d→R) (good : CentroidBlock m→Prop)
    (og : ∀ i,good (o i)) (ag : ∀ i,good (A i))
    (s : Nat→R) (K H Q S G : R) (s0 : ∀ t,0≤s t) (H0 : 0≤H) (Q0 : 0≤Q) (S0 : 0≤S) (G0 : 0≤G)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin d→R)
    (B : Fin 2→CentroidBlock m) (bg : ∀ i,good (B i))
    (cA cB : R) (ca : 0<cA) (cb : 0<cB)
    (qa : 0<dot (v (A 0)) (v (A 0))) (qb : 0<dot (v (B 0)) (v (B 0)))
    (ra : ∀ j,v (A 1) j= -(cA*v (A 0) j))
    (rb : ∀ j,v (B 1) j= -(cB*v (B 0) j))
    (az : ∀ i,ω (A i)=0) (bz : ∀ i,ω (B i)=0) :
    let N := fun t D=>centroidRawProfile (Z t D)
    (∀ D,good D→RealConverges (fun t=>rawCentroidInverse Z t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>rawCentroidInverse Z t D*Z t D j) (v D j)) →
    (∀ D,good D→RealConverges (fun t=>s t*N t D) 0) →
    (∀ t i j,realAbs (axisDefect (W t) i j)≤(H*(s t*s t))*N t (o i)*N t (o j)) →
    (∀ t D,good D→∀ j,realAbs (dot (Z t D) (W t j))≤(Q*s t)*N t D*N t (o j)) →
    (∀ t,(H*(s t*s t))*finSum (fun i=>N t (o i)*N t (o i))≤1/2) →
    (∀ t i j,o i≠o j→realAbs (axisDefect (W t) i j)≤(G*(s t*s t))*(K-dot (Z t (o i)) (Z t (o j)))) →
    (∀ t i D,good D→o i≠D→realAbs (dot (W t i) (Z t D))≤(S*s t)*(K-dot (Z t (o i)) (Z t D))) →
    (∀ t D E,good D→good E→D≠E→dot (Z t D) (Z t E)≤K) →
    ∃ τ : Nat→Nat,StrictSteps τ ∧
      Nonempty (PhysicalPairInitialPacket (fun t=>W (τ t)) W0 o A (fun t=>Z (τ t)) good (fun t=>s (τ t)) K S v ×
        PhysicalPairInitialPacket (fun t=>W (τ t)) W0 o B (fun t=>Z (τ t)) good (fun t=>s (τ t)) K S v) := by
  intro N cw cv shr gc xc sm gs xs cap
  obtain ⟨ζ,zs,⟨a⟩⟩ := physical_opposite_pair_initial_packet W W0 hW WL o A Z good og ag s K H Q S G
    s0 H0 Q0 S0 G0 ω v cA ca qa ra az cw cv shr gc xc sm gs xs cap
  have JL (X : Nat→R) (x : R) (H : RealConverges X x) := limit_along_strict_steps X x H ζ zs
  obtain ⟨σ,ss,⟨b⟩⟩ := physical_opposite_pair_initial_packet (fun t=>W (ζ t)) W0 (fun t=>hW (ζ t))
    (fun i j=>JL _ _ (WL i j)) o B (fun t=>Z (ζ t)) good og bg (fun t=>s (ζ t)) K H Q S G
    (fun t=>s0 (ζ t)) H0 Q0 S0 G0 ω v cB cb qb rb bz (fun D gd=>JL _ _ (cw D gd))
    (fun D gd j=>JL _ _ (cv D gd j)) (fun D gd=>JL _ _ (shr D gd))
    (fun t=>gc (ζ t)) (fun t=>xc (ζ t)) (fun t=>sm (ζ t)) (fun t=>gs (ζ t))
    (fun t=>xs (ζ t)) (fun t=>cap (ζ t))
  exact ⟨fun t=>ζ (σ t),fun t=>Nat.lt_of_lt_of_le (zs (σ t))
    (AwgnBisection.strict_steps_mono ζ zs _ _ (ss t)),⟨a.along σ ss,b⟩⟩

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
