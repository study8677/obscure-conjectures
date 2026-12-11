import AWGNTenthSingleSupportClosed
import AWGNPairRegularFullSupportFixedProbesReady

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_pos div_mul_cancel)
open AwgnBisection (StrictSteps)

theorem vanishes_if_spanning_polar_orthogonal {k d : Nat} (V : Fin k→Fin d→R)
    (c : Fin k→R) (x : Fin d→R) (eq : x=(fun j=> -(coordinates V c j)))
    (orth : ∀ i,dot (V i) x=0) : x=(fun _=>0) := by
  have H := negative_frame_dot_eq_sum V c x
  rw [←eq] at H
  have f : (fun i=>c i*(-dot (V i) x))=(fun _=>0) := by funext i;rw [orth];grind only
  rw [f,AwgnFieldProjection.finSum_zero] at H
  exact funext (AwgnFieldProjection.dot_self_eq_zero x H)

set_option maxHeartbeats 17000000 in
theorem ThreePairsTwoRegularDivergentPacket.full_support_closed {m n f : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+5)→R}
    {L : ThreePairsTwoRegularLabels base ω v} {F : Fin f→CentroidBlock m} {y : Fin f→Fin (n+5)→R}
    {Z : Nat→CentroidBlock m→Fin (n+5)→R} {s : Nat→R} {K : R}
    (P : ThreePairsTwoRegularDivergentPacket base ω v L F y Z s K)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (sL : RealConverges s 0)
    (mass : ∀ B∈base,ω B+coordSize (v B)=1)
    (fg : ∀ i,F i∈base) (fa : ∀ i j k,F i≠L.A j k) (df : ∀ a i,L.D a≠F i)
    (r : Fin 3) (wz : (P.pk r).weight=0) (pos : ∀ i,i≠r→0<(P.pk i).weight)
    (act : ∀ a,0<P.b (Fin.castAdd f r) a)
    (perp : ∀ i,i≠r→∀ a,dot (v (L.D a)) (P.pk i).val=0)
    (perpF : ∀ i a,dot (v (L.D a)) (y i)=0) :
    let A := pairRegularSites (L.A r) L.D
    let B := fun (i : Fin 2)=>L.A (spare_two_of_three r i)
    ∃ σ : Nat→Nat,StrictSteps σ ∧ ∃ γ : Nat→Fin 4→R,
      (∀ t i,0≤γ t i) ∧ (∀ t,finSum (γ t)=1) ∧
      HasTargetDotEdges ((2+f)+1) (fun t=>Fin.cases
        (coordinates (fun i=>Z (σ t) (A i)) (γ t))
        (Fin.addCases (fun i=>coordinates (fun j=>Z (σ t) (B i j)) ((P.pk (spare_two_of_three r i)).α (σ t)))
          (fun i=>Z (σ t) (F i)))) := by
  classical
  intro A B
  let ix := spare_two_of_three r
  have ne i := spare_two_of_three_avoids r i
  have ixinj {i j : Fin 2} (h : ix i=ix j) : i=j := spare_two_of_three_injective r _ _ h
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
  let C : Fin 3→Fin (n+5)→R := Fin.cases C0 (fun i=>v (D i))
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
    apply three_pair_two_polar_full_span P.W0 (fun i=>v (L.A i 0)) (fun i=>v (D i)) geom.1 L.ee L.dd
      (fun i j=>norm _ (L.am j 0) i) (fun i j=>norm _ (L.dm j) i) L.eo x xW ?_ (fun i=>xc i.succ)
    intro i
    rcases spare_two_of_three_covers r i with h|⟨j,h⟩
    · rw [h]
      have H := xc 0
      change dot C0 x=0 at H
      rw [eC,dot_scale_left_real] at H
      have I := inverse_positive_of_positive _ aP
      have T := div_mul_cancel (a:=(1:R)) (show dot (v (VA 0)) (v (VA 0))≠0 by grind only)
      have S := congrArg (fun w:R=>w*dot (v (VA 0)) (v (VA 0))) H
      change dot (v (VA 0)) x=0
      grind only
    · simpa only [h,B,ix] using xb j 0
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
  have ag i : A i∈base := Fin.addCases (m:=2) (n:=2)
    (fun i=>by simpa only [A,pairRegularSites,Fin.addCases_left] using L.am r i)
    (fun i=>by simpa only [A,pairRegularSites,Fin.addCases_right] using L.dm i) i
  have ai : Function.Injective A := by
    intro i j
    refine Fin.addCases (motive:=fun i=>A i=A j→i=j) ?_ ?_ i
    · intro l
      refine Fin.addCases (motive:=fun j=>A (Fin.castAdd 2 l)=A j→Fin.castAdd 2 l=j) ?_ ?_ j
      · intro t h
        have U : VA l=VA t := by simpa only [A,pairRegularSites,Fin.addCases_left] using h
        exact congrArg (Fin.castAdd 2) (L.ai r U)
      · intro t h
        have U : VA l=D t := by simpa only [A,pairRegularSites,Fin.addCases_left,Fin.addCases_right] using h
        exact False.elim (L.ad t r l U.symm)
    · intro l
      refine Fin.addCases (motive:=fun j=>A (Fin.natAdd 2 l)=A j→Fin.natAdd 2 l=j) ?_ ?_ j
      · intro t h
        have U : D l=VA t := by simpa only [A,pairRegularSites,Fin.addCases_left,Fin.addCases_right] using h
        exact False.elim (L.ad l r t U)
      · intro t h
        have U : D l=D t := by simpa only [A,pairRegularSites,Fin.addCases_right] using h
        exact congrArg (Fin.natAdd 2) (L.di U)
  have aRep : (P.pk r).val=(fun j=> -(coordinates (fun i=>v (D i)) (P.b (Fin.castAdd f r)) j)) := by
    simpa only [Fin.addCases_left] using P.be (Fin.castAdd f r)
  obtain ⟨J,γ,γp,γm,rate,probe⟩ := physical_pair_regular_full_support_fixed_probes_ready P.W P.W0 Z P.o
    (fun D=>D∈base) VA D (L.am r) L.dm ai s w (P.pk r).major α (fun t i=>inv t (D i))
    K P.H P.Q P.Sa P.Ga K0 P.frame sp wp
    (fun _ _=>compact_weight_positive _ _) (P.pk r).am (v (VA 0)) (P.pk r).val
    (fun i=>v (D i)) (P.b (Fin.castAdd f r)) act aRep cI
    (P.pk r).major0 (P.pk r).majorN (P.pk r).majorL sL (by simpa only [id,wz] using (P.pk r).weightL)
    (fun i=>by rw [←L.dz];exact P.iw _ (L.dm i)) zR (fun i=>P.iv _ (L.dm i)) basePacket U' (P.pk r).valL
    (fun i=>covering_pair_external_relative_five (P.pk r) (D i) (L.dm i) (L.ad i r)) proj
  let τ := fun t=>t+J
  have ts : StrictSteps τ := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J
  let T := fun (X : Nat→R) (c : R) (h : RealConverges X c)=>limit_along_strict_steps X c h τ ts
  let fτ := physical_mixed_frame_along_strict_steps Z P.W P.o (fun D=>D∈base) s K P.H P.Q P.Sa P.Ga τ ts P.frame
  let pc := fun i=>(P.pk (ix i)).rebase τ ts
  have vf i : y i=(fun _=>0) :=
    vanishes_if_spanning_polar_orthogonal (fun i=>v (D i)) (P.b (Fin.natAdd 3 i)) (y i)
      (by simpa only [Fin.addCases_right] using P.be (Fin.natAdd 3 i)) (perpF i)
  have vb i : (P.pk (ix i)).val=(fun _=>0) :=
    vanishes_if_spanning_polar_orthogonal (fun i=>v (D i)) (P.b (Fin.castAdd f (ix i))) (P.pk (ix i)).val
      (by simpa only [Fin.addCases_left] using P.be (Fin.castAdd f (ix i))) (perp _ (ne i))
  have bl i j : RealConverges (fun t=>orthogonalResidual (fun l=>P.W (τ t) ((P.pk (ix i)).p l))
      ((P.pk (ix i)).h (τ t)) (coordinates (fun j=>Z (τ t) (B i j)) ((P.pk (ix i)).α (τ t))) j) 0 := by
    have H := recovery_limit_when_weight_positive _ _ _ _ (pos _ (ne i)) ((P.pk (ix i)).weightL) ((P.pk (ix i)).valL j)
    have z : (P.pk (ix i)).val j/(P.pk (ix i)).weight=0 := by
      have eq := congrFun (vb i) j;rw [eq];grind only
    rw [z] at H
    exact T _ _ H
  have dis Q (p : ∀ j,Q≠VA j) (q : ∀ i,Q≠D i) j : Q≠A j := Fin.addCases (m:=2) (n:=2)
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
