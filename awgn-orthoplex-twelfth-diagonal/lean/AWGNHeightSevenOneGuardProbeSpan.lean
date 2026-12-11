import AWGNHeightSevenOneGuardLabels
import AWGNPairTriangleProbeSpanTerminal

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 3800000 in
theorem four_axes_one_guard_full_span {n : Nat}
    (W : Fin n→Fin (n+5)→R) (V : Fin 4→Fin (n+5)→R)
    (D : Fin 1→Fin (n+5)→R) (WI : CoordinateIndependent W)
    (VI : CoordinateIndependent V) (DI : CoordinateIndependent D)
    (wv : ∀ i j,dot (W i) (V j)=0) (wd : ∀ i j,dot (W i) (D j)=0)
    (vd : ∀ i j,dot (V i) (D j)=0) (x : Fin (n+5)→R)
    (xw : ∀ i,dot (W i) x=0) (xv : ∀ i,dot (V i) x=0) (xd : ∀ i,dot (D i) x=0) :
    x=(fun _=>0) := by
  let H := joinVectors W V
  let G := joinVectors H D
  have HI : CoordinateIndependent H := AwgnFieldProjection.independent_orthogonal_join W V WI VI wv
  have hd i j : dot (H i) (D j)=0 := Fin.addCases (motive:=fun i=>dot (H i) (D j)=0)
    (fun i=>by simpa only [H,joinVectors,Fin.addCases_left] using wd i j)
    (fun i=>by simpa only [H,joinVectors,Fin.addCases_right] using vd i j) i
  have GI : CoordinateIndependent G := AwgnFieldProjection.independent_orthogonal_join H D HI DI hd
  have hx i : dot (H i) x=0 := Fin.addCases (motive:=fun i=>dot (H i) x=0)
    (fun i=>by simpa only [H,joinVectors,Fin.addCases_left] using xw i)
    (fun i=>by simpa only [H,joinVectors,Fin.addCases_right] using xv i) i
  have gx (i : Fin (n+5)) : dot x (G i)=0 := by
    rw [dot_comm]
    exact Fin.addCases (motive:=fun i=>dot (G i) x=0)
      (fun i=>by simpa only [G,joinVectors,Fin.addCases_left] using hx i)
      (fun i=>by simpa only [G,joinVectors,Fin.addCases_right] using xd i) i
  obtain ⟨c,hc⟩ := AwgnFieldProjection.basis_spans G GI x
  have Z := congrArg (dot x) hc
  rw [AwgnFieldProjection.dot_coordinates] at Z
  have zz : (fun i=>c i*dot x (G i))=(fun _=>0) := by funext i;rw [gx,AwgnFieldToolkit.mul_zero]
  rw [zz,AwgnFieldProjection.finSum_zero] at Z
  exact funext (AwgnFieldProjection.dot_self_eq_zero x Z.symm)

set_option maxHeartbeats 18000000 in
theorem one_guard_terminal_probe_span {m n a h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+5)→R}
    {rk : Fin 2→Nat} {hr : rk 0+rk 1=4} {L : HeightSevenOneGuardLabels base ω v rk hr}
    {Z : Nat→CentroidBlock m→Fin (n+5)→R} {s : Nat→R} {K : R}
    (W : Nat→Fin n→Fin (n+5)→R) (W0 : Fin n→Fin (n+5)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (o : Fin n→CentroidBlock m) (H Q Sa Ga : R)
    (fr : PhysicalMixedFrameTail Z W o (fun D=>D∈base) s K H Q Sa Ga)
    (pk : ∀ i,SimplexCompactCovering W W0 Z o (fun D=>D∈base) (L.A i) s K Sa v id)
    (iw : ∀ D∈base,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D∈base,∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j))
    (sp : ∀ t,0<s t) (r q : Fin 2) (rq : r≠q)
    (A : Fin a→CentroidBlock m) (ag : ∀ i,A i∈base) (ai : Function.Injective A)
    (bd : ∀ i j,L.A q i≠A j)
    (E : Fin h→Fin (n+5)→R)
    (known : ∀ x : Fin (n+5)→R,(∀ i,dot (E i) x=0)→
      (∀ i,dot (v (L.A r i)) x=0) ∧ (∀ i,dot (v (L.D i)) x=0))
    (ρ : Nat→Nat) (rs : StrictSteps ρ) (γ : Nat→Fin a→R)
    (gp : ∀ t i,0<γ t i) (gm : ∀ t,finSum (γ t)=1)
    (rate : ∀ i j,RealConverges (fun t=>s (ρ t)*s (ρ t)*zeroSelfDeficit (fun l=>Z (ρ t) (A l)) K i j*γ t j/γ t i) 0)
    (probe : ∀ t i,dot (E i) (orthogonalResidual (W (ρ t)) (fr.2.2.2.2.2.2.2.1 (ρ t))
      (coordinates (fun j=>Z (ρ t) (A j)) (γ t)))=0) :
    ∃ σ : Nat→Nat,StrictSteps σ ∧
      Nonempty (ZeroMergedBlockCrossPacket (fun t=>W (ρ (σ t))) (fun t=>Z (ρ (σ t))) o (fun D=>D∈base)
        (fun t=>s (ρ (σ t))) K Sa A (fun t=>γ (σ t))) := by
  let Wρ := fun t=>W (ρ t)
  let lim := fun (u : Nat→R) (a : R) (h : RealConverges u a)=>limit_along_strict_steps u a h ρ rs
  let frρ := physical_mixed_frame_along_strict_steps Z W o (fun D=>D∈base) s K H Q Sa Ga ρ rs fr
  obtain ⟨k,p,loc,po,pi,co,_,hp⟩ := selected_union_owner_frame Wρ frρ.2.2.2.2.2.2.2.1 o A
    (fun i : Fin 0=>Fin.elim0 i) (fun i=>Fin.elim0 i)
  obtain ⟨σ,ss,Ω,x,wL,xL,_,xM,xW,xE,pol,_,B,eq⟩ :=
    compact_merge_against_optional_guard_five Wρ W0 (fun i j=>lim _ _ (WL i j)) (fun t=>Z (ρ t)) o (fun D=>D∈base)
      (fun t=>s (ρ t)) K H Q Sa Ga (fun t=>sp (ρ t)) frρ A ag (fun _ _ h=>ai h)
      p loc pi po co hp γ gp gm rate E (L.A q) (L.am q) bd v ω ((pk q).rebase ρ rs) probe (fun D dg=>lim _ _ (iw D dg)) (fun D dg j=>lim _ _ (iv D dg j))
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
  have geom := physical_mixed_frame_limit_geometry W W0 WL Z o (fun D=>D∈base) s K H Q Sa Ga fr
  have norm D (dg : D∈base) i : dot (W0 i) (v D)=0 :=
    geom.2.1 _ dg _ _ (fun _=>AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _))
      (fun _=>compact_weight_profile_mass _ _) (iv _ dg) i
  have x0 := four_axes_one_guard_full_span W0 (fun i=>v (L.A (twoSimplexTailPick rk hr i).1 (twoSimplexTailPick rk hr i).2))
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
  have E : (fun t=>orthogonalResidual (fun i=>W (ρ (σ t)) (B.p i)) (B.hp t)
        (coordinates (fun i=>Z (ρ (σ t)) (A i)) (γ (σ t))) j)=_ := funext (fun t=>congrFun (eq t) j)
  change RealConverges (fun t=>orthogonalResidual (fun i=>W (ρ (σ t)) (B.p i)) (B.hp t)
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
