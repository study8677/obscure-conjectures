import AWGNThreeSimplexRankOneDoubleClosedFive
import AWGNTenthFullSupportClosed
import AWGNTenthActualTwoPairsThreeRegularBegin
import AWGNPairRegularFullSupportFixedProbesReady

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt mul_pos div_mul_cancel)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 3800000 in
theorem two_pair_three_polar_full_span {n : Nat}
    (W : Fin n→Fin (n+5)→R) (V : Fin 2→Fin (n+5)→R)
    (D : Fin 3→Fin (n+5)→R) (WI : CoordinateIndependent W)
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

set_option maxHeartbeats 17000000 in
theorem TwoPairsThreeRegularDivergentPacket.full_support_closed {m n f : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+5)→R}
    {L : TwoPairsThreeRegularLabels base ω v} {F : Fin f→CentroidBlock m} {y : Fin f→Fin (n+5)→R}
    {Z : Nat→CentroidBlock m→Fin (n+5)→R} {s : Nat→R} {K : R}
    (P : TwoPairsThreeRegularDivergentPacket base ω v L F y Z s K)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (sL : RealConverges s 0)
    (mass : ∀ B∈base,ω B+coordSize (v B)=1)
    (fg : ∀ i,F i∈base) (fa : ∀ i j k,F i≠L.A j k) (df : ∀ a i,L.D a≠F i)
    (r : Fin 2) (wz : (P.pk r).weight=0) (b : Fin 3→R) (act : ∀ a,0<b a)
    (aRep : (P.pk r).val=(fun j=> -(coordinates (fun a=>v (L.D a)) b j)))
    (perp : ∀ i,i≠r→∀ a,dot (v (L.D a)) (P.pk i).val=0)
    (perpF : ∀ i a,dot (v (L.D a)) (y i)=0) :
    let A := pairRegularSites (L.A r) L.D
    let B := fun (_ : Fin 1)=>L.A (other_polar_label r)
    ∃ σ : Nat→Nat,StrictSteps σ ∧ ∃ γ : Nat→Fin 5→R,
      (∀ t i,0≤γ t i) ∧ (∀ t,finSum (γ t)=1) ∧
      HasTargetDotEdges ((1+f)+1) (fun t=>Fin.cases
        (coordinates (fun i=>Z (σ t) (A i)) (γ t))
        (Fin.addCases (m:=1) (fun i=>coordinates (fun j=>Z (σ t) (B i j)) ((P.pk (other_polar_label r)).α (σ t)))
          (fun i=>Z (σ t) (F i)))) := by
  classical
  intro A B
  let ix := fun (_ : Fin 1)=>other_polar_label r
  have ne (i : Fin 1) : ix i≠r := other_polar_label_ne r
  have ixinj {i j : Fin 1} (_ : ix i=ix j) : i=j := Subsingleton.elim _ _
  let VA := L.A r
  let D := L.D
  let α := (P.pk r).α
  let U := fun t=>coordinates (fun i=>Z t (VA i)) (α t)
  let U' := fun t=>orthogonalResidual (fun i=>P.W t ((P.pk r).p i)) ((P.pk r).h t) (U t)
  let w := fun t=>compactSiteWeight (fun _ : Fin 1=>U' t) 0
  let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
  let hw := P.frame.2.2.2.2.2.2.2.1
  have wp t : 0<w t := compact_weight_positive _ _
  have av : ∃ j,(P.pk r).val j≠0 := by
    by_cases H : ∃ j,(P.pk r).val j≠0
    · exact H
    · have V : (P.pk r).val=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun h=>H ⟨j,h⟩))
      have Z := (P.pk r).mass
      rw [wz,V] at Z
      simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at Z
      grind only
  have aP : 0<dot (v (VA 0)) (v (VA 0)) := by
    apply centroid_heavy_self_positive
    have H := mass _ (L.am r 0)
    rwa [L.az,AwgnFieldToolkit.zero_add] at H
  let C0 := fun j=>v (VA 0) j/dot (v (VA 0)) (v (VA 0))
  let C : Fin 4→Fin (n+5)→R := Fin.cases C0 (fun i=>v (D i))
  have eC : C0=(fun j=>(1/dot (v (VA 0)) (v (VA 0)))*v (VA 0) j) := by funext j;dsimp [C0];grind only
  have cP : 0<dot C0 C0 := by
    have J := inverse_positive_of_positive _ aP
    rw [eC,dot_scale_right_real,dot_scale_left_real]
    exact mul_pos J (mul_pos J aP)
  have cD i : dot C0 (v (D i))=0 := by rw [eC,dot_scale_left_real,L.eo r i,AwgnFieldToolkit.mul_zero]
  have cI : CoordinateIndependent C := append_singleton_orthogonal_basis_general (fun i=>v (D i)) C0 L.dd cP cD
  have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.Sa P.Ga P.frame
  have norm D (dg : D∈base) i : dot (P.W0 i) (v D)=0 :=
    geom.2.1 D dg _ _ (fun t=>le_of_lt (compact_weight_positive _ _))
      (fun t=>compact_weight_profile_mass _ _) (P.iv D dg) i
  have span x (xW : ∀ i,dot (P.W0 i) x=0) (xc : ∀ i,dot (C i) x=0) (xb : ∀ i j,dot (v (B i j)) x=0) :
      x=(fun _=>0) := by
    apply two_pair_three_polar_full_span P.W0 (fun i=>v (L.A i 0)) (fun i=>v (D i)) geom.1 L.ee L.dd
      (fun i j=>norm _ (L.am j 0) i) (fun i j=>norm _ (L.dm j) i) L.eo x xW ?_ (fun i=>xc i.succ)
    intro i
    rcases two_polar_label_covers r i with h|h
    · rw [h]
      have H := xc 0
      change dot C0 x=0 at H
      rw [eC,dot_scale_left_real] at H
      have I := inverse_positive_of_positive _ aP
      have T := div_mul_cancel (a:=(1:R)) (show dot (v (VA 0)) (v (VA 0))≠0 by grind only)
      have S := congrArg (fun w:R=>w*dot (v (VA 0)) (v (VA 0))) H
      change dot (v (VA 0)) x=0
      grind only
    · simpa only [h,B,ix] using xb 0 0
  have basePacket : normalizedPhysicalPairPacket P.W hw (fun i j=>Z i (VA j)) s α w (v (VA 0)) (P.pk r).val :=
    ⟨(P.pk r).ap,physical_opposite_pair_full_normalizer P.W P.W0 P.WL Z P.o (fun D=>D∈base)
      s K P.H P.Q P.Sa P.Ga P.frame VA (L.am r) (P.pk r).p (P.pk r).h α (P.pk r).ap (P.pk r).am w wp
      (fun i=>v (VA i)) (P.pk r).val av (P.pk r).Wval (P.c r) (P.cp r) (P.op r) aP (P.pk r).side (P.pk r).sideL
      (fun i=>P.iv _ (L.am r i)) (P.pk r).valL (P.pk r).sideOrth⟩
  have zR i : RealConverges (fun t=>s t/inv t (D i)) 0 := by
    have E t : s t/inv t (D i)=s t*centroidRawProfile (Z t (D i)) := by
      have M : inv t (D i)*centroidRawProfile (Z t (D i))=1 := compact_weight_profile_mass _ _
      have nz : inv t (D i)≠0 := by have H:=compact_weight_positive (fun _ : Fin 1=>Z t (D i)) 0;change 0<inv t (D i) at H;grind only
      have P := div_mul_cancel (a:=s t) nz
      have Q := div_mul_cancel (a:=1) nz
      grind only
    simpa only [E] using P.frame.1 _ (L.dm i)
  have proj i := raw_normal_compact_limit_preserved P.W P.W0 hw geom.1 P.WL (fun t=>Z t (D i))
    (fun t=>inv t (D i)) (v (D i)) (norm _ (L.dm i)) (P.iv _ (L.dm i))
  have ag i : A i∈base := Fin.addCases (m:=2) (n:=3)
    (fun i=>by simpa only [A,pairRegularSites,Fin.addCases_left] using L.am r i)
    (fun i=>by simpa only [A,pairRegularSites,Fin.addCases_right] using L.dm i) i
  have ai : Function.Injective A := fin_join_injective_disjoint VA D (L.ai r) L.di
    (fun i j=>Ne.symm (L.ad j r i))
  obtain ⟨J,γ,γp,γm,rate,probe⟩ := physical_pair_regular_full_support_fixed_probes_ready P.W P.W0 Z P.o
    (fun D=>D∈base) VA D (L.am r) L.dm ai s w (P.pk r).major α (fun t i=>inv t (D i))
    K P.H P.Q P.Sa P.Ga K0 P.frame sp wp
    (fun _ _=>compact_weight_positive _ _) (P.pk r).am (v (VA 0)) (P.pk r).val
    (fun i=>v (D i)) b act aRep cI
    (P.pk r).major0 (P.pk r).majorN (P.pk r).majorL sL (by simpa only [id,wz] using (P.pk r).weightL)
    (fun i=>by rw [←L.dz];exact P.iw _ (L.dm i)) zR (fun i=>P.iv _ (L.dm i)) basePacket U' (P.pk r).valL
    (fun i=>covering_pair_external_relative_five (P.pk r) (D i) (L.dm i) (L.ad i r)) proj
  let τ := fun t=>t+J
  have ts : StrictSteps τ := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J
  let T := fun (X : Nat→R) (c : R) (h : RealConverges X c)=>limit_along_strict_steps X c h τ ts
  let fτ := physical_mixed_frame_along_strict_steps Z P.W P.o (fun D=>D∈base) s K P.H P.Q P.Sa P.Ga τ ts P.frame
  let pc := fun i=>(P.pk (ix i)).rebase τ ts
  have vf i : y i=(fun _=>0) :=
    vanishes_if_spanning_polar_orthogonal (fun i=>v (D i)) (P.b (Fin.natAdd 2 i)) (y i)
      (by simpa only [Fin.addCases_right] using P.be (Fin.natAdd 2 i)) (perpF i)
  have vb i : (P.pk (ix i)).val=(fun _=>0) :=
    vanishes_if_spanning_polar_orthogonal (fun i=>v (D i)) (P.b (Fin.castAdd f (ix i))) (P.pk (ix i)).val
      (by simpa only [Fin.addCases_left] using P.be (Fin.castAdd f (ix i))) (perp _ (ne i))
  have bl i j : RealConverges (fun t=>orthogonalResidual (fun l=>P.W (τ t) ((P.pk (ix i)).p l))
      ((P.pk (ix i)).h (τ t)) (coordinates (fun j=>Z (τ t) (B i j)) ((P.pk (ix i)).α (τ t))) j) 0 := by
    have P0 : 0<(P.pk (ix i)).weight := by
      have H := (P.pk (ix i)).mass
      rw [vb i] at H
      simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at H
      grind only
    have H := recovery_limit_when_weight_positive _ _ _ _ P0 ((P.pk (ix i)).weightL) ((P.pk (ix i)).valL j)
    have z : (P.pk (ix i)).val j/(P.pk (ix i)).weight=0 := by
      have eq := congrFun (vb i) j;rw [eq];grind only
    rw [z] at H
    exact T _ _ H
  have dis Q (p : ∀ j,Q≠VA j) (q : ∀ i,Q≠D i) j : Q≠A j := Fin.addCases (m:=2) (n:=3)
    (motive:=fun i=>Q≠A i)
    (fun i=>by simpa only [A,pairRegularSites,Fin.addCases_left] using p i)
    (fun i=>by simpa only [A,pairRegularSites,Fin.addCases_right] using q i) j
  obtain ⟨σ,ss,out⟩ := antipodal_family_with_zero_merge_target_edges_five (fun t=>P.W (τ t)) P.W0
    (fun i j=>T _ _ (P.WL i j)) (fun t=>Z (τ t)) P.o (fun D=>D∈base) (fun t=>s (τ t))
    K P.H P.Q P.Sa P.Ga (fun t=>sp _) fτ A ag ai γ γp γm rate C B (fun i=>L.am (ix i))
    (fun i j=>dis _ (L.aa _ _ (ne i) j) (fun d=>Ne.symm (L.ad d (ix i) j)))
    (fun i j h=>L.aa _ _ (fun eq=>h (ixinj eq))) v ω (fun i=>L.az (ix i))
    (fun i=>L.l (ix i)) (fun i=>L.lp (ix i)) (fun i=>L.lz (ix i)) span pc bl F fg
    (fun i=>dis _ (fa i r) (fun k=>Ne.symm (df k i))) (fun i j=>fa i (ix j))
    (fun i j=>by simpa only [vf] using T _ _ (P.yf i j)) probe
    (fun D dg=>T _ _ (P.iw D dg)) (fun D dg j=>T _ _ (P.iv D dg j))
  exact ⟨(fun t=>τ (σ t)),strict_steps_compose_sequences τ σ ts ss,(fun t=>γ (σ t)),
    (fun t i=>le_of_lt (γp _ i)),(fun t=>γm _),out⟩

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
