import AWGNFourteenthFivePairSelectors
import AWGNTenthActualFourPairsSingletonEnergy
import AWGNFourteenthSingleActiveRegularRichFirstStepSevenResidual
import AWGNSecondRetuneFromActualRates
import AWGNFivePairTwoPolarFullSpanSevenResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt mul_nonneg)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 20000000 in
theorem FivePairsTwoRegularDivergentPacketSevenResidual.single_support_closed {m n f : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {L : FivePairsTwoRegularLabelsSevenResidual base ω v} {F : Fin f→CentroidBlock m} {y : Fin f→Fin (n+7)→R}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FivePairsTwoRegularDivergentPacketSevenResidual base ω v L F y Z s K)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (mass : ∀ B∈base,ω B+coordSize (v B)=1)
    (fg : ∀ i,F i∈base) (fi : Function.Injective F)
    (fa : ∀ i j k,F i≠L.A j k) (df : ∀ a i,L.D a≠F i)
    (r : Fin 5) (a : Fin 2) (wz : (P.pk r).weight=0)
    (pos : ∀ i,i≠r→0<(P.pk i).weight)
    (act : 0<P.b (Fin.castAdd f r) a) (ina : P.b (Fin.castAdd f r) (other_polar_label a)=0)
    (perp : ∀ i,i≠r→dot (v (L.D a)) (P.pk i).val=0)
    (perpF : ∀ i,dot (v (L.D a)) (y i)=0) :
    let A := appendReservedOwner (appendReservedOwner (L.A r) (L.D a)) (L.D (other_polar_label a))
    let B := fun (i : Fin 4)=>L.A (spare_four_of_fiveSevenResidual r i)
    ∃ σ : Nat→Nat,StrictSteps σ ∧ ∃ γ : Nat→Fin 4→R,
      (∀ t i,0≤γ t i) ∧ (∀ t,finSum (γ t)=1) ∧
      HasTargetDotEdges ((4+f)+1) (fun t=>Fin.cases
        (coordinates (fun i=>Z (σ t) (A i)) (γ t))
        (Fin.addCases (fun i=>coordinates (fun j=>Z (σ t) (B i j)) ((P.pk (spare_four_of_fiveSevenResidual r i)).α (σ t)))
          (fun i=>Z (σ t) (F i)))) := by
  classical
  intro A B
  let d := other_polar_label a
  let A0 := appendReservedOwner (L.A r) (L.D a)
  let ix := spare_four_of_fiveSevenResidual r
  have ne i := spare_four_of_five_avoidsSevenResidual r i
  have ixinj {i j : Fin 4} (h : ix i=ix j) : i=j := spare_four_of_five_injectiveSevenResidual r _ _ h
  obtain ⟨ψ,ps,γ,γp,γm,rates,ed|⟨Q,b,bp,g,gp,gap,sRoom,aRoom,dRoom,glob,q0,qL,rel,Bz,Fz⟩⟩ :=
    P.first_single_support_step_with_recycled_history K0 sp mass fg fi fa df r a wz pos act ina perp perpF
  · let θ := fun t=>appendReservedOwner (γ t) (0:R)
    have θ0 t i : 0≤θ t i := Fin.addCases (m:=3) (n:=1) (motive:=fun i=>0≤θ t i)
      (fun i=>by simpa only [θ,append_reserved_owner_left] using le_of_lt (γp t i))
      (fun i=>by simp only [θ,append_reserved_owner_right];exact AwgnFieldToolkit.le_refl) i
    have θm t : finSum (θ t)=1 := by
      rw [show θ t=appendReservedOwner (γ t) 0 from rfl,appended_reserved_owner_mass,γm,AwgnFieldToolkit.add_zero]
    have Eq t : coordinates (fun j=>Z (ψ t) (A j)) (θ t)=coordinates (fun j=>Z (ψ t) (A0 j)) (γ t) := by
      funext j
      unfold coordinates
      rw [AwgnFieldProjection.finSum_partition (m:=3) (k:=1)]
      simp only [A,A0,θ,append_reserved_owner_left,append_reserved_owner_right,AwgnFieldToolkit.zero_mul,
        AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero]
    exact ⟨ψ,ps,θ,θ0,θm,by simpa only [Eq] using ed⟩
  · let M := fun t=>Z (ψ t)
    let W := fun t=>P.W (ψ t)
    let ss := fun t=>s (ψ t)
    let fr := physical_mixed_frame_along_strict_steps Z P.W P.o (fun D=>D∈base) s K P.H P.Q P.Sa P.Ga ψ ps P.frame
    let hw := fr.2.2.2.2.2.2.2.1
    let q := fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>M t D) 0
    let z := fun t=>inv t (L.D d)
    let U := fun t=>coordinates (fun j=>M t (A0 j)) (γ t)
    let C : Fin 1→CentroidBlock m := fun _=>L.D d
    let x := fun j=> -(b*v (L.D d) j)
    let T := fun (u : Nat→R) (c : R) (h : RealConverges u c)=>limit_along_strict_steps u c h ψ ps
    have a0g j : A0 j∈base := Fin.addCases (m:=2) (n:=1) (motive:=fun j=>A0 j∈base)
      (fun j=>by simpa only [A0,append_reserved_owner_left] using L.am r j)
      (fun j=>by simpa only [A0,append_reserved_owner_right] using L.dm a) j
    have ag j : A j∈base := Fin.addCases (m:=3) (n:=1) (motive:=fun j=>A j∈base)
      (fun j=>by simpa only [A,A0,append_reserved_owner_left] using a0g j)
      (fun j=>by simpa only [A,d,append_reserved_owner_right] using L.dm d) j
    have DA : L.D d≠L.D a := fun h=>other_polar_label_ne a (L.di h)
    have a0i : Function.Injective A0 := append_reserved_owner_injective _ _ (L.ai r) (fun i=>Ne.symm (L.ad a r i))
    have ai : Function.Injective A := append_reserved_owner_injective _ _ a0i (fun i=>Ne.symm
      (Fin.addCases (m:=2) (n:=1) (motive:=fun i=>L.D d≠A0 i)
        (fun i=>by simpa only [A0,append_reserved_owner_left] using L.ad d r i)
        (fun i=>by simpa only [A0,append_reserved_owner_right] using DA) i))
    have dis Y (p : ∀ i,Y≠L.A r i) (u : ∀ j,Y≠L.D j) i : Y≠A i := by
      refine Fin.addCases (m:=3) (n:=1) (motive:=fun i=>Y≠A i) ?_ ?_ i
      · intro i
        rw [show A (Fin.castAdd 1 i)=A0 i from append_reserved_owner_left _ _ _]
        exact Fin.addCases (m:=2) (n:=1) (motive:=fun i=>Y≠A0 i)
          (fun i=>by simpa only [A0,append_reserved_owner_left] using p i)
          (fun i=>by simpa only [A0,append_reserved_owner_right] using u a) i
      · intro i;simpa only [A,d,append_reserved_owner_right] using u d
    let E : Fin 2→Fin (n+7)→R := Fin.cases (v (L.A r 1)) (fun _ : Fin 1=>v (L.D a))
    let V : Fin 1→Fin (n+7)→R := fun _=>v (L.D d)
    let ED := joinVectors E V
    have G := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base)
      s K P.H P.Q P.Sa P.Ga P.frame
    have normals D (dg : D∈base) i : dot (P.W0 i) (v D)=0 := G.2.1 D dg _ _
      (fun t=>le_of_lt (compact_weight_positive _ _)) (fun t=>compact_weight_profile_mass _ _) (P.iv D dg) i
    have cross : dot (v (L.D d)) (v (L.D a))=0 := P.sep _ d a ina act
    have ac (j : Fin 2) : dot (v (L.A r 1)) (v (L.D j))=0 := by
      rw [show v (L.A r 1)=(fun i=>(-P.c r)*v (L.A r 0) i) by funext i;rw [P.op];grind only,
        dot_scale_left_real,L.eo,AwgnFieldToolkit.mul_zero]
    have ep : 0<dot (v (L.A r 1)) (v (L.A r 1)) := by
      apply centroid_heavy_self_positive
      have H := mass _ (L.am r 1)
      rwa [L.az,AwgnFieldToolkit.zero_add] at H
    have singleton (x : Fin (n+7)→R) (p : 0<dot x x) :
        CoordinateIndependent (fun _ : Fin 1=>x) :=
      AwgnFieldProjection.orthogonal_independent _ (fun _ e=>by change dot x x=0 at e;grind only)
        (fun i j h=>False.elim (h (Subsingleton.elim _ _)))
    have EIN : CoordinateIndependent E := by
      apply AwgnFieldProjection.orthogonal_independent
      · intro j
        exact Fin.cases (motive:=fun j=>dot (E j) (E j)≠0) (by change dot (v (L.A r 1)) (v (L.A r 1))≠0;grind only)
          (fun _=>by change dot (v (L.D a)) (v (L.D a))≠0;have H := L.dp a;grind only) j
      · intro i j h
        have choice k : k=(0:Fin 2) ∨ k=1 := (show ∀ k : Fin 2,k=0 ∨ k=1 by decide) k
        rcases choice i with hi|hi <;> rcases choice j with hj|hj
        · exact False.elim (h (hi.trans hj.symm))
        · rw [hi,hj];exact ac a
        · rw [hi,hj,dot_comm];exact ac a
        · exact False.elim (h (hi.trans hj.symm))
    have EI : CoordinateIndependent ED :=
      AwgnFieldProjection.independent_orthogonal_join _ _ EIN
        (singleton _ (L.dp d)) (fun i _=>
          Fin.cases (motive:=fun i=>dot (E i) (v (L.D d))=0) (ac d) (fun _=>(dot_comm _ _).trans cross) i)
    have E0 i j : dot (P.W0 i) (E j)=0 :=
      Fin.cases (motive:=fun j=>dot (P.W0 i) (E j)=0) (normals _ (L.am r 1) i) (fun _=>normals _ (L.dm a) i) j
    have EW i j : dot (P.W0 i) (ED j)=0 :=
      Fin.addCases (motive:=fun j=>dot (P.W0 i) (ED j)=0)
        (fun j=>by simpa only [ED,joinVectors,Fin.addCases_left] using E0 i j)
        (fun j=>by simpa only [ED,joinVectors,Fin.addCases_right,V] using normals _ (L.dm d) i) j
    let pick : Fin 2→Fin 3 := Fin.cases (Fin.castAdd 1 (1:Fin 2)) (fun _=>Fin.natAdd 2 (0:Fin 1))
    have atPick i : v (A0 (pick i))=E i := Fin.cases (motive:=fun i=>v (A0 (pick i))=E i)
      (by simp only [A0,pick,E,Fin.cases_zero,append_reserved_owner_left])
      (fun i=>by simp only [A0,pick,E,Fin.cases_succ,append_reserved_owner_right]) i
    let coeff : Nat→Fin 2→Fin 3→R := fun t i j=>if j=pick i then inv t (A0 j) else 0
    have cRoom i j : ∃ B:R,0≤B ∧ ∃ N,∀ t,N≤t→realAbs (coeff t i j/(g t*γ t j))≤B := by
      by_cases h : j=pick i
      · subst j
        have ex : ∃ c:R,RealConverges (fun t=>inv t (A0 (pick i))/(g t*γ t (pick i))) c := by
          refine Fin.cases (motive:=fun i=>∃ c:R,RealConverges
            (fun t=>inv t (A0 (pick i))/(g t*γ t (pick i))) c) ?_ ?_ i
          · exact ⟨0,by simpa only [pick,Fin.cases_zero,A0,append_reserved_owner_left] using aRoom⟩
          · intro i
            exact ⟨_,by simpa only [pick,Fin.cases_succ,A0,append_reserved_owner_right] using dRoom⟩
        obtain ⟨c,cl⟩ := ex
        obtain ⟨B,Bp,N,BN⟩ := eventual_bound _ _ cl
        refine ⟨B,le_of_lt Bp,N,fun t ht=>?_⟩
        simp only [coeff,ite_true]
        have H := BN t ht
        unfold realAbs
        split <;> grind only
      · refine ⟨0,AwgnFieldToolkit.le_refl,0,fun t _=>?_⟩
        have eq : coeff t i j/(g t*γ t j)=0 := by simp only [coeff,h,ite_false];grind only
        rw [eq];unfold realAbs;split <;> grind only
    have cL i j : RealConverges (fun t=>coordinates (fun l=>orthogonalResidual (W t) (hw t) (M t (A0 l))) (coeff t i) j)
        (E i j) := by
      have S t : coordinates (fun l=>orthogonalResidual (W t) (hw t) (M t (A0 l))) (coeff t i) j=
          inv t (A0 (pick i))*orthogonalResidual (W t) (hw t) (M t (A0 (pick i))) j := by
        unfold coordinates
        have C : (fun l=>coeff t i l*orthogonalResidual (W t) (hw t) (M t (A0 l)) j)=
          (fun l=>if l=pick i then inv t (A0 l)*orthogonalResidual (W t) (hw t) (M t (A0 l)) j else 0) := by
          funext l;dsimp [coeff];split <;> grind only
        rw [C,AwgnFieldProjection.finSum_single]
      have H := raw_normal_compact_limit_preserved W P.W0 hw G.1 (fun i j=>T _ _ (P.WL i j))
        (fun t=>M t (A0 (pick i))) (fun t=>inv t (A0 (pick i))) (v (A0 (pick i)))
        (normals _ (a0g _)) (fun j=>T _ _ (P.iv _ (a0g _) j)) j
      rw [atPick] at H
      simpa only [S] using H
    have deficit : RealConverges (fun t=>q t*z t*(K-dot (U t) (M t (L.D d)))) (-(dot x (v (L.D d)))) :=
      nested_fine_macro_deficit_limit U (fun t=>M t (L.D d)) Q (fun t=>M t (L.D d)) q z K x (v (L.D d))
        (fun t=>le_of_lt (compact_weight_positive _ _)) (fun t=>le_of_lt (compact_weight_positive _ _)) q0
        (by simpa only [L.dz] using T _ _ (P.iw _ (L.dm d))) qL (fun j=>T _ _ (P.iv _ (L.dm d) j)) rel
    obtain ⟨J,θ,θp,θm,rate,probe⟩ := multistage_regular_exact_retune_from_actual_rates W P.W0 G.1
      (fun i j=>T _ _ (P.WL i j)) E V EI EW M P.o (fun D=>D∈base) A0 C ag ai ss q g K P.H P.Q P.Sa P.Ga fr
      (fun t=>sp _) gp (fun t=>compact_weight_positive _ _) gap γ coeff γp γm cRoom x (fun _=>b) (fun _=> -(dot x (v (L.D d))))
      (fun _=>bp) (by funext j;unfold coordinates;simp only [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,
        AwgnFieldToolkit.add_zero,V,x]) cL (fun _ j=>T _ _ (P.iv _ (L.dm d) j))
      (fun _=>by simpa only [L.dz] using T _ _ (P.iw _ (L.dm d))) glob (fun _=>deficit) sRoom rates
    let η := fun t=>t+J
    have eη : StrictSteps η := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J
    let ρ := fun t=>ψ (η t)
    have rs : StrictSteps ρ := strict_steps_compose_sequences ψ η ps eη
    let Tρ := fun (u : Nat→R) (c : R) (h : RealConverges u c)=>limit_along_strict_steps u c h ρ rs
    let fρ := physical_mixed_frame_along_strict_steps Z P.W P.o (fun D=>D∈base) s K P.H P.Q P.Sa P.Ga ρ rs P.frame
    let pc := fun i=>(P.pk (ix i)).rebase ρ rs
    have span x (xw : ∀ i,dot (P.W0 i) x=0) (xe : ∀ i,dot (ED i) x=0)
        (xb : ∀ i j,dot (v (B i j)) x=0) : x=(fun _=>0) := by
      apply five_pair_two_polar_full_spanSevenResidual P.W0 (fun i=>v (L.A i 0)) (fun j=>v (L.D j)) G.1 L.ee L.dd
        (fun i j=>normals _ (L.am j 0) i) (fun i j=>normals _ (L.dm j) i) L.eo x xw ?_ ?_
      · intro i
        rcases spare_four_of_five_coversSevenResidual r i with h|⟨j,h⟩
        · rw [h]
          have H := xe 0
          change dot (v (L.A r 1)) x=0 at H
          rw [show v (L.A r 1)=(fun j=>(-P.c r)*v (L.A r 0) j) by
            funext j;rw [P.op];grind only,dot_scale_left_real] at H
          have C := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show -(P.c r)≠0 by have M:=P.cp r;grind only)
          have E := congrArg (fun z:R=>z*(1/(-P.c r))) H
          grind only
        · simpa only [h,B,ix] using xb j 0
      · intro j
        rcases two_polar_label_covers a j with h|h
        · rw [h]
          exact xe (Fin.castAdd 1 (1:Fin 2))
        · rw [h]
          exact xe (Fin.natAdd 2 (0:Fin 1))
    have bLim i j : RealConverges (fun t=>orthogonalResidual (fun k=>P.W (ρ t) ((P.pk (ix i)).p k))
        ((P.pk (ix i)).h (ρ t)) (coordinates (fun j=>Z (ρ t) (B i j)) ((P.pk (ix i)).α (ρ t))) j) 0 := by
      have H := recovery_limit_when_weight_positive _ _ _ _ (pos _ (ne i)) ((P.pk (ix i)).weightL) ((P.pk (ix i)).valL j)
      have D : (P.pk (ix i)).val j/(P.pk (ix i)).weight=0 := by have E:=Bz i j;rw [E];grind only
      rw [D] at H
      exact Tρ _ _ H
    obtain ⟨δ,ds,last⟩ := antipodal_family_with_zero_merge_target_edges_universalResidual (fun t=>P.W (ρ t)) P.W0
      (fun i j=>Tρ _ _ (P.WL i j)) (fun t=>Z (ρ t)) P.o (fun D=>D∈base)
      (fun t=>s (ρ t)) K P.H P.Q P.Sa P.Ga (fun t=>sp _) fρ A ag ai θ θp θm rate ED B (fun i=>L.am (ix i))
      (fun i j=>dis _ (L.aa _ _ (ne i) j) (fun k=>Ne.symm (L.ad k (ix i) j)))
      (fun i j h=>L.aa _ _ (fun e=>h (ixinj e))) v ω (fun i=>L.az (ix i)) (fun i=>L.l (ix i))
      (fun i=>L.lp (ix i)) (fun i=>L.lz (ix i)) span pc bLim F fg
      (fun i=>dis _ (fa i r) (fun k=>Ne.symm (df k i))) (fun i j=>fa i (ix j))
      (fun i j=>by simpa only [Fz] using Tρ _ _ (P.yf i j)) probe
      (fun D dg=>Tρ _ _ (P.iw D dg)) (fun D dg j=>Tρ _ _ (P.iv D dg j))
    exact ⟨(fun t=>ρ (δ t)),strict_steps_compose_sequences ρ δ rs ds,(fun t=>θ (δ t)),
      (fun t i=>le_of_lt (θp _ i)),(fun t=>θm _),last⟩

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for q in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains q do
          throwError m!"unexpected axiom {q} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
