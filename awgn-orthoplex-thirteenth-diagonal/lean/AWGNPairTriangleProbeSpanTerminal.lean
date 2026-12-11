import AWGNPairTriangleBoundedPartnerTarget

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 18000000 in
theorem PairTriangleTwoRegularDivergentPacket.terminal_probe_span {m n f a h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+5)→R}
    {L : PairTriangleTwoRegularLabels base ω v} {F : Fin f→CentroidBlock m} {y : Fin f→Fin (n+5)→R}
    {Z : Nat→CentroidBlock m→Fin (n+5)→R} {s : Nat→R} {K : R}
    (P : PairTriangleTwoRegularDivergentPacket base ω v L F y Z s K)
    (sp : ∀ t,0<s t) (r q : Fin 2) (rq : r≠q)
    (A : Fin a→CentroidBlock m) (ag : ∀ i,A i∈base) (ai : Function.Injective A)
    (bd : ∀ i j,L.A q i≠A j)
    (E : Fin h→Fin (n+5)→R)
    (known : ∀ x : Fin (n+5)→R,(∀ i,dot (E i) x=0)→
      (∀ i,dot (v (L.A r i)) x=0) ∧ (∀ i,dot (v (L.D i)) x=0))
    (ρ : Nat→Nat) (rs : StrictSteps ρ) (γ : Nat→Fin a→R)
    (gp : ∀ t i,0<γ t i) (gm : ∀ t,finSum (γ t)=1)
    (rate : ∀ i j,RealConverges (fun t=>s (ρ t)*s (ρ t)*zeroSelfDeficit (fun l=>Z (ρ t) (A l)) K i j*γ t j/γ t i) 0)
    (probe : ∀ t i,dot (E i) (orthogonalResidual (P.W (ρ t)) (P.frame.2.2.2.2.2.2.2.1 (ρ t))
      (coordinates (fun j=>Z (ρ t) (A j)) (γ t)))=0) :
    ∃ σ : Nat→Nat,StrictSteps σ ∧
      Nonempty (ZeroMergedBlockCrossPacket (fun t=>P.W (ρ (σ t))) (fun t=>Z (ρ (σ t))) P.o (fun D=>D∈base)
        (fun t=>s (ρ (σ t))) K P.Sa A (fun t=>γ (σ t))) := by
  let Pρ := P.along ρ rs
  obtain ⟨k,p,loc,po,pi,co,_,hp⟩ := selected_union_owner_frame Pρ.W Pρ.frame.2.2.2.2.2.2.2.1 P.o A
    (fun i : Fin 0=>Fin.elim0 i) (fun i=>Fin.elim0 i)
  obtain ⟨σ,ss,Ω,x,wL,xL,_,xM,xW,xE,pol,_,B,eq⟩ :=
    compact_merge_against_optional_guard_five Pρ.W Pρ.W0 Pρ.WL (fun t=>Z (ρ t)) P.o (fun D=>D∈base)
      (fun t=>s (ρ t)) K P.H P.Q P.Sa P.Ga (fun t=>sp (ρ t)) Pρ.frame A ag (fun _ _ h=>ai h)
      p loc pi po co hp γ gp gm rate E (L.A q) (L.am q) bd v ω (Pρ.pk q) probe Pρ.iw Pρ.iv
  have xA i : ∀ j,dot (v (L.A i j)) x=0 := by
    rcases two_polar_label_covers r i with h|h
    · rw [h];exact (known x xE).1
    · have qr : q=other_polar_label r := by
        rcases two_polar_label_covers r q with hq|hq
        · exact False.elim (rq hq.symm)
        · exact hq
      rw [h,←qr]
      exact positive_dependency_polar_is_orthogonal (fun i=>v (L.A q i)) (L.l q) (L.lp q) (L.lz q) x
        (fun i=>pol _ (L.am q i) (bd i) (L.az q i))
  have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.Sa P.Ga P.frame
  have norm D (dg : D∈base) i : dot (P.W0 i) (v D)=0 :=
    geom.2.1 _ dg _ _ (fun _=>AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _))
      (fun _=>compact_weight_profile_mass _ _) (P.iv _ dg) i
  have x0 := three_axes_two_guards_full_span P.W0 (fun i=>v (L.A (pairTriangleTail i).1 (pairTriangleTail i).2))
    (fun i=>v (L.D i)) geom.1 L.ei L.dd (fun i j=>norm _ (L.am _ _) i)
    (fun i j=>norm _ (L.dm j) i) (fun i j=>L.eo _ _ j) x xW (fun i=>xA _ _) (known x xE).2
  have Ω1 : Ω=1 := by
    rw [x0] at xM
    have Z : coordSize (fun _ : Fin (n+5)=>(0:R))=0 := by simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero]
    rwa [Z,AwgnFieldToolkit.add_zero] at xM
  refine ⟨σ,ss,⟨B.toZero (fun j=>?_ )⟩⟩
  have Q := Ω1 ▸ wL
  have F := xL j
  rw [congrFun x0 j] at F
  have M := recovery_limit_when_weight_positive _ _ _ _ (show (0:R)<1 by grind only) Q F
  have E : (fun t=>orthogonalResidual (fun i=>P.W (ρ (σ t)) (B.p i)) (B.hp t)
        (coordinates (fun i=>Z (ρ (σ t)) (A i)) (γ (σ t))) j)=_ := funext (fun t=>congrFun (eq t) j)
  change RealConverges (fun t=>orthogonalResidual (fun i=>P.W (ρ (σ t)) (B.p i)) (B.hp t)
    (coordinates (fun i=>Z (ρ (σ t)) (A i)) (γ (σ t))) j) 0
  rw [E]
  simpa only [show (0:R)/1=0 by grind only] using M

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
