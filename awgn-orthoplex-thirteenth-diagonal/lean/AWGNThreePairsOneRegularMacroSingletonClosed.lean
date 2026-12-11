import AWGNThreePairsOneRegularMacroSingletonFirst
import AWGNPhysicalPairedRetuneFromActualRates
import AWGNThreePairsOneRegularMacroSingletonHalfplane
import AWGNPairFirstPhysicalRecycledFive
import AWGNOpposedProbedMergeUnderPairGuardFive

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnBisection (StrictSteps)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 22000000 in
theorem ThreePairsOneRegularMultiMacroPacket.opposed_macro_with_singleton_closed {m n f : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+5)→R}
    {A : Fin 3→Fin 2→CentroidBlock m} {F : Fin f→CentroidBlock m} {y : Fin f→Fin (n+5)→R}
    {Z : Nat→CentroidBlock m→Fin (n+5)→R} {s : Nat→R} {K : R}
    (P : ThreePairsOneRegularMultiMacroPacket base ω v A F y Z s K)
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (ag : ∀ i j,A i j∈base) (ai : ∀ i,Function.Injective (A i))
    (dis : ∀ i j,i≠j→∀ a b,A i a≠A j b)
    (fi : Function.Injective F) (fg : ∀ i,F i∈base) (fd : ∀ i j k,F i≠A j k)
    (az : ∀ i j,ω (A i j)=0) (ep : ∀ i,0<dot (v (A i 0)) (v (A i 0)))
    (l : Fin 3→Fin 2→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>v (A i j)) (l i)=(fun _=>0))
    (D : CentroidBlock m) (dg : D∈base) (dz : ω D=0) (dp : 0<dot (v D) (v D))
    (da : ∀ i j,D≠A i j) (df : ∀ i,D≠F i)
    (EI : CoordinateIndependent (fun i=>v (A i 1)))
    (DE : ∀ i,dot (v (A i 1)) (v D)=0)
    (pairOr : ∀ i j,i≠j→dot (v (A i 1)) (v (A j 1))=0)
    (DE0 : ∀ i,dot (v (A i 0)) (v D)=0)
    (r t k : Fin 3) (rt : r≠t) (kr : k≠r) (kt : k≠t)
    (rz : (P.pk r).weight=0) (tz : (P.pk t).weight=0) (kp : 0<(P.pk k).weight)
    (ab : OpposedNormalRays (v D) (P.pk r).val) :
    let M := appendReservedOwner (A r) D
    let A₅ : Fin 5→CentroidBlock m := Fin.addCases (m:=3) (n:=2) (motive:=fun _=>CentroidBlock m) M (A t)
    ∃ σ,StrictSteps σ ∧ ∃ α : Nat→Fin 5→R,
      (∀ t i,0≤α t i) ∧ (∀ t,finSum (α t)=1) ∧
      HasTargetDotEdges (2+f) (fun t=>Fin.cases (coordinates (fun i=>Z (σ t) (A₅ i)) (α t))
        (Fin.addCases (m:=1) (fun _=>coordinates (fun j=>Z (σ t) (A k j)) ((P.pk k).α (σ t)))
          (fun i=>Z (σ t) (F i)))) := by
  intro M A₅
  obtain ⟨ψ,ps,γ,γp,γm,rates,phase⟩ := P.opposed_macro_with_singleton_recycled_first_merge
    K0 sp ag ai dis fi fg fd az ep l lp lz D dg dz dp da df EI DE DE0 r t k rt kr kt rz tz kp ab
  rcases phase with H | ⟨Q,c,g,Cal,cp,gp,gap,sRoom,cRoom,cL,q0,qL,glob,rel,Bz,Fz⟩
  · let θ : Nat→Fin 5→R := fun t=>Fin.addCases (m:=3) (n:=2) (γ t) (fun _=>0)
    have θm t : finSum (θ t)=1 := by
      unfold θ
      rw [joined_atom_sum,γm,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero]
    have θ0 t j : 0≤θ t j := Fin.addCases (m:=3) (n:=2) (motive:=fun j=>0≤θ t j)
      (fun j=>by simpa only [θ,Fin.addCases_left] using le_of_lt (γp t j))
      (fun _=>by simp only [θ,Fin.addCases_right];exact AwgnFieldToolkit.le_refl) j
    have Eq t : coordinates (fun j=>Z (ψ t) (A₅ j)) (θ t)=coordinates (fun j=>Z (ψ t) (M j)) (γ t) := by
      funext j
      unfold coordinates
      rw [AwgnFieldProjection.finSum_partition (m:=3) (k:=2)]
      simp only [A₅,θ,Fin.addCases_left,Fin.addCases_right,AwgnFieldToolkit.zero_mul,
        AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero]
    exact ⟨ψ,ps,θ,θ0,θm,by simpa only [Eq] using H⟩
  · let Zψ := fun u=>Z (ψ u)
    let Wψ := fun u=>P.W (ψ u)
    let sψ := fun u=>s (ψ u)
    let good := fun D=>D∈base
    let fψ := physical_mixed_frame_along_strict_steps Z P.W P.o good s K P.H P.Q P.Sa P.Ga ψ ps P.frame
    let κ := fun u=>compactSiteWeight (fun _ : Fin 1=>Q u) 0
    let I := fun u=>compactSiteWeight (fun _ : Fin 1=>Zψ u (A t 1)) 0
    let G := fun u=>coordinates (fun j=>Zψ u (M j)) (γ u)
    let q := (P.pk t).val
    let a₁ := v (A t 1)
    let E : Fin 2→Fin (n+5)→R := Fin.cases (v (A r 1)) (fun _ : Fin 1=>v D)
    let E₄ := AwgnFieldProjection.joinVectors E (Fin.cases q (fun _ : Fin 1=>a₁))
    let Lψ := fun (u : Nat→R) (c : R) (h : RealConverges u c)=>limit_along_strict_steps u c h ψ ps
    obtain ⟨Qp,Qe,QD,ray,_,_⟩ :=
      P.macro_singleton_opposed_halfplane ag dis fg fi fd az l lp lz D dg dz dp da df EI DE r t k rt kr kt rz tz ab
    have vop i : 0<dot (v (A i 1)) (v (A i 1)) := by
      have E : v (A i 1)=(fun j=>(-P.c i)*v (A i 0) j) := by funext j;rw [P.op];grind only
      rw [E,dot_scale_left_real,dot_scale_right_real]
      have H := AwgnFieldToolkit.mul_pos (AwgnFieldToolkit.mul_pos (P.cp i) (P.cp i)) (ep i)
      grind only
    have Eind : CoordinateIndependent E := independent_orthogonal_cons (v (A r 1)) _ (vop r)
      (one_row_independent_of_positive _ dp) (fun _=>DE r)
    have Eq i : dot (E i) q=0 :=
      Fin.cases (motive:=fun i=>dot (E i) q=0) (Qe r) (fun _=>(AwgnFieldProjection.dot_comm _ _).trans QD) i
    have Ea i : dot (E i) a₁=0 :=
      Fin.cases (motive:=fun i=>dot (E i) a₁=0) (pairOr r t rt) (fun _=>(AwgnFieldProjection.dot_comm _ _).trans (DE t)) i
    have qa : dot q a₁=0 := (AwgnFieldProjection.dot_comm _ _).trans (Qe t)
    have mg i : good (M i) := Fin.addCases (m:=2) (n:=1) (motive:=fun i=>good (M i))
      (fun j=>by simpa only [M,append_reserved_owner_left] using ag r j)
      (fun j=>by simpa only [M,append_reserved_owner_right] using dg) i
    have mi : Function.Injective M := append_reserved_owner_injective _ _ (ai r) (fun i=>Ne.symm (da r i))
    have md Y (yr : ∀ j,Y≠A r j) (yd : Y≠D) i : Y≠M i :=
      Fin.addCases (m:=2) (n:=1) (motive:=fun i=>Y≠M i)
        (fun j=>by simpa only [M,append_reserved_owner_left] using yr j)
        (fun j=>by simpa only [M,append_reserved_owner_right] using yd) i
    have g5 i : A₅ i∈base := Fin.addCases (m:=3) (n:=2) (motive:=fun i=>A₅ i∈base)
      (fun j=>by simpa only [A₅,Fin.addCases_left] using mg j)
      (fun j=>by simpa only [A₅,Fin.addCases_right] using ag t j) i
    have dis5 Y (yr : ∀ j,Y≠A r j) (yt : ∀ j,Y≠A t j) (yd : Y≠D) i : Y≠A₅ i :=
      Fin.addCases (m:=3) (n:=2) (motive:=fun i=>Y≠A₅ i)
        (fun j=>by simpa only [A₅,Fin.addCases_left] using md _ yr yd j)
        (fun j=>by simpa only [A₅,Fin.addCases_right] using yt j) i
    have i5 : Function.Injective A₅ := fin_join_injective_disjoint M (A t) mi (ai t)
      (fun i j=>Ne.symm (md _ (dis t r (Ne.symm rt) j) (Ne.symm (da t j)) i))
    obtain ⟨RB⟩ := physical_divergent_pair_centered_rates_five P.W P.W0 P.WL Z P.o good (A t) (ag t)
      s K P.H P.Q P.Sa P.Ga P.frame v (P.pk t) tz (P.c t) (P.cp t) (P.op t) (ep t) (fun j=>P.iv _ (ag t j))
    let u := fun j=>RB.w (ψ j)
    let β := fun j=>(P.pk t).α (ψ j)
    have ul : RealConverges u 0 := by
      have L := Lψ _ _ RB.wl
      change RealConverges u (P.pk t).weight at L
      rwa [tz] at L
    have dft := nested_fine_macro_deficit_limit G (fun j=>coordinates (fun i=>Zψ j (A t i)) (β j))
      Q (fun j=>orthogonalResidual (fun i=>P.W (ψ j) ((P.pk t).p i)) ((P.pk t).h (ψ j))
        (coordinates (fun i=>Zψ j (A t i)) (β j))) κ u K (fun j=> -(c*q j)) q
      (fun t=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (RB.wp _)) q0 ul qL
      (fun j=>Lψ _ _ (RB.ownMacroL j)) rel
    have br := covered_raw_within_rate (fun u i=>Z u (A t i)) (P.pk t).α s (P.pk t).major K K0
      (P.pk t).ap (P.pk t).major0 (P.pk t).majorN
      (fun u i j ne=>P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 u _ _ (ag t i) (ag t j) (fun h=>ne (ai t h)))
      (P.pk t).majorL
    obtain ⟨J,θ,θp,θm,θrate,eprobe,qprobe,vprobe⟩ := multistage_paired_exact_retune_from_actual_rates Wψ
      E q a₁ Eind Qp (vop t) qa Eq Ea Zψ P.o good M (A t) g5 i5 sψ κ g u I K P.H P.Q P.Sa P.Ga
      fψ gp (fun _=>compact_weight_positive _ _) (fun _=>RB.wp _) (fun _=>compact_weight_positive _ _)
      gap γ Cal β γp γm (fun j=> (P.pk t).ap (ψ j)) (fun j=>(P.pk t).am (ψ j)) cRoom c _ cp
      cL (fun j=>Lψ _ _ (RB.macroL j)) (fun j=>Lψ _ _ (RB.rawScaledL 1 j)) glob dft
      (Lψ _ _ (RB.fine 1)) sRoom (fun i=>Lψ _ _ (RB.scaleRoom i)) rates (fun i j=>Lψ _ _ (br i j))
    let η := fun j=>j+J
    have es : StrictSteps η := fun j=>Nat.add_lt_add_right (Nat.lt_succ_self j) J
    let ρ := fun j=>ψ (η j)
    have rs := strict_steps_compose_sequences ψ η ps es
    let Lρ := fun (u : Nat→R) (c : R) (h : RealConverges u c)=>limit_along_strict_steps u c h ρ rs
    let fρ := physical_mixed_frame_along_strict_steps Z P.W P.o good s K P.H P.Q P.Sa P.Ga ρ rs P.frame
    let pc := fun (_ : Fin 1)=>(P.pk k).rebase ρ rs
    let B : Fin 1→Fin 2→CentroidBlock m := fun _=>A k
    let raw := fun j=>orthogonalResidual (P.W (ρ j)) (P.frame.2.2.2.2.2.2.2.1 (ρ j))
      (coordinates (fun i=>Z (ρ j) (A₅ i)) (θ j))
    have probe j i : dot (E₄ i) (raw j)=0 := by
      refine Fin.addCases (m:=2) (n:=2) (motive:=fun i=>dot (E₄ i) (raw j)=0) ?_ ?_ i
      · intro i;simpa only [E₄,AwgnFieldProjection.joinVectors,Fin.addCases_left] using eprobe j i
      · intro i
        refine Fin.cases (motive:=fun i=>dot (E₄ (Fin.natAdd 2 i)) (raw j)=0) (qprobe j) ?_ i
        intro l
        have L : l=0 := Subsingleton.elim _ _
        subst l
        exact vprobe j
    have span x (xW : ∀ i,dot (P.W0 i) x=0) (xE : ∀ i,dot (E₄ i) x=0)
        (xB : ∀ i j,dot (v (B i j)) x=0) : x=(fun _=>0) := by
      have x0 (i : Fin 3) : dot (v (A i 1)) x=0 := by
        rcases three_distinct_fin_three_cover r t k i rt kr kt with h|h|h
        · rw [h];exact xE 0
        · rw [h];exact xE 3
        · rw [h];exact xB 0 1
      have xD : dot (v D) x=0 := xE 1
      have dx : dot x q=0 := (AwgnFieldProjection.dot_comm _ _).trans (xE 2)
      obtain ⟨z,z0,eq⟩ := ray x xW x0 xD (by rw [dx];exact AwgnFieldToolkit.le_refl)
      have Q' : x=(fun j=>(-z)*q j) := funext (fun j=>by rw [eq];grind only)
      rw [Q',dot_scale_left_real] at dx
      have Pp : 0<dot q q := Qp
      have H := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show dot q q≠0 by grind only)
      have G := congrArg (fun x:R=>x*(1/dot q q)) dx
      funext j;rw [eq];grind only
    have pb0 (_ : Fin 1) j : RealConverges (fun t=>orthogonalResidual (fun i=>P.W (ρ t) ((P.pk k).p i))
        ((P.pk k).h (ρ t)) (coordinates (fun u=>Z (ρ t) (A k u)) ((P.pk k).α (ρ t))) j) 0 := by
      have H := recovery_limit_when_weight_positive _ _ _ _ kp ((P.pk k).weightL) ((P.pk k).valL j)
      have D : (P.pk k).val j/(P.pk k).weight=0 := by rw [Bz];grind only
      rw [D] at H
      exact Lρ _ _ H
    obtain ⟨δ,ds,last⟩ := antipodal_family_with_zero_merge_target_edges_five (fun t=>P.W (ρ t)) P.W0
      (fun i j=>Lρ _ _ (P.WL i j)) (fun t=>Z (ρ t)) P.o good (fun t=>s (ρ t)) K P.H P.Q P.Sa P.Ga
      (fun t=>sp _) fρ A₅ g5 i5 θ θp θm θrate E₄ B (fun _=>ag k)
      (fun _ j=>dis5 _ (dis k r kr j) (dis k t kt j) (Ne.symm (da k j)))
      (fun j i h=>False.elim (h (Subsingleton.elim j i))) v ω (fun _=>az k) (fun _=>l k)
      (fun _=>lp k) (fun _=>lz k) span pc pb0 F fg
      (fun i=>dis5 _ (fd i r) (fd i t) (Ne.symm (df i))) (fun i _=>fd i k)
      (fun i j=>by simpa only [Fz] using Lρ _ _ (P.yf i j)) probe
      (fun D hd=>Lρ _ _ (P.iw D hd)) (fun D hd j=>Lρ _ _ (P.iv D hd j))
    have sz : (1+f)+1=2+f := by omega
    exact ⟨(fun t=>ρ (δ t)),strict_steps_compose_sequences ρ δ rs ds,(fun t=>θ (δ t)),
      (fun t i=>le_of_lt (θp _ i)),(fun t=>θm _),by simpa only [pc,PairCoveringCompactOnFive.rebase,sz] using last⟩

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
