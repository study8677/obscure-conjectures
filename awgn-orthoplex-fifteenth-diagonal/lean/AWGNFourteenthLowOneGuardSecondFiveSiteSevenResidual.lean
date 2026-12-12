import AWGNPreparedSingleMergeNoGuardsSevenResidual
import AWGNFourteenthLowOneGuardAfterActivationSevenResidual
import AWGNPhysicalFiveProbeRetuneFromActualRates
import AWGNThreeSimplexRankOneDoubleClosedFive

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 32000000 in
theorem LowOneGuardInitialActivationSevenResidual.second_opposed_five_site_terminal {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} (hq : B.q=2) (hb : B.b=1) (small : h≤8)
    {i j : Fin B.q} (ij : i≠j) (tet : B.k j=4) {d : Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+7)→R}
    (H : LowOneGuardInitialActivationSevenResidual B i j d P y) (dep : H.secondOpposed) (K0 : 0≤K) (sp : ∀ t,0<s t)
    (yl : ∀ u l,RealConverges (fun t=>Z t (B.F u) l) (y u l)) :
    OneMacroTerminalSevenResidual base Z B.F (f+h-7) := by
  classical
  obtain ⟨σ,ss,x,D,kz,wL,xL,xG,⟨c,cp,ce⟩,yQ⟩ := dep
  let A := B.activatesOneSites i d
  let C := B.A j
  let good := fun D=>D∈base
  let p := fun u=>(P.cov u).pk
  let q := (p j).val
  let E := B.activatesOneProbes i d
  let ρ := fun t=>H.stage.σ (σ t)
  have rs : StrictSteps ρ := strict_steps_compose_sequences H.stage.σ σ H.stage.ss ss
  let Sρ := fun (U : Nat→R) (a : R) (H : RealConverges U a)=>limit_along_strict_steps U a H ρ rs
  let Sσ := fun (U : Nat→R) (a : R) (H : RealConverges U a)=>limit_along_strict_steps U a H σ ss
  let Wρ := fun t=>P.W (ρ t)
  let Zρ := fun t=>Z (ρ t)
  let sρ := fun t=>s (ρ t)
  let fr := physical_mixed_frame_along_strict_steps Z P.W P.o good s K P.H P.Q P.S P.G ρ rs P.frame
  let α := fun t=>H.stage.θ (σ t)
  let Cal := fun t=>H.stage.Cal (σ t)
  let g := fun t=>H.stage.g (σ t)
  let U := fun t=>coordinates (fun u=>Zρ t (A u)) (α t)
  let Pr := fun t=>orthogonalResidual (fun u=>Wρ t (D.p u)) (D.hp t) (U t)
  let G := fun t=>orthogonalResidual (Wρ t) (fr.2.2.2.2.2.2.2.1 t) (U t)
  let κ := fun t=>compactSiteWeight (fun _ : Fin 1=>Pr t) 0
  let PC := (p j).rebase ρ rs
  let QC := PC.asPrepared (fun t=>sp (ρ t))
  let β := PC.α
  let V := fun t=>coordinates (fun u=>Zρ t (C u)) (β t)
  let Vr := fun t=>orthogonalResidual (fun u=>Wρ t (QC.p u)) (QC.hp t) (V t)
  obtain ⟨rates⟩ := (P.cov j).centered P.WL P.frame (B.am j) kz (B.lp j) (B.lm j) (B.lz j) (fun l=>P.iv _ (B.am j l))
  let u := fun t=>rates.w (ρ t)
  have bc : B.k j+1=5 := by rw [tet]
  let cast := Fin.cast tet.symm
  let c1 := (cast (0:Fin 4)).succ
  let c2 := (cast (1:Fin 4)).succ
  let c3 := (cast (2:Fin 4)).succ
  let c4 := (cast (3:Fin 4)).succ
  let z := v (C c1)
  let z' := v (C c2)
  let z'' := v (C c3)
  let z''' := v (C c4)
  let V2 : Fin 4→Fin (n+7)→R := fun i=>v (C (cast i).succ)
  let I := fun t=>compactSiteWeight (fun _ : Fin 1=>Zρ t (C c1)) 0
  let Jj := fun t=>compactSiteWeight (fun _ : Fin 1=>Zρ t (C c2)) 0
  let Jk := fun t=>compactSiteWeight (fun _ : Fin 1=>Zρ t (C c3)) 0
  let Jl := fun t=>compactSiteWeight (fun _ : Fin 1=>Zρ t (C c4)) 0
  have xnz : ∃ l,x l≠0 := by
    obtain ⟨u,nu⟩ := physical_covering_val_nonzero_of_weight_zero (p j) kz
    refine ⟨u,?_⟩
    intro hz
    have E:=ce u
    rw [hz,AwgnFieldToolkit.zero_add] at E
    have T := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show c≠0 by grind only)
    have H := congrArg (fun a:R=>a*(1/c)) E
    change q u≠0 at nu
    grind only
  have pos (x : Fin (n+7)→R) (xn : ∃ u,x u≠0) : 0<dot x x := by
    obtain ⟨u,nu⟩ := xn
    have h := AwgnFieldProjection.dot_self_nonneg x
    apply Classical.byContradiction
    intro e
    exact nu (AwgnFieldProjection.dot_self_eq_zero x (by grind only) u)
  have qp : 0<dot q q := pos q (physical_covering_val_nonzero_of_weight_zero (p j) kz)
  have V2I : CoordinateIndependent V2 := independent_rows_cast tet.symm (fun u=>v (C u.succ)) (B.tail_independent j)
  let L3 : Fin 5→Fin (n+7)→R := Fin.cases q V2
  have LI : CoordinateIndependent L3 := independent_orthogonal_cons q V2 qp V2I
    (fun u=>(dot_comm _ _).trans ((p j).Aval (cast u).succ))
  have L3E : L3=fiveProbeBasis q z z' z'' z''' := by
    funext i
    rcases five_probe_index_cases i with rfl|rfl|rfl|rfl|rfl <;> rfl
  have QI : CoordinateIndependent (fiveProbeBasis q z z' z'' z''') := L3E ▸ LI
  have Eq e : dot (E e) q=0 := H.pJ e
  have Ez e : dot (E e) z=0 := H.pTail e c1
  have Ez' e : dot (E e) z'=0 := H.pTail e c2
  have Ez'' e : dot (E e) z''=0 := H.pTail e c3
  have Ez''' e : dot (E e) z'''=0 := H.pTail e c4
  have dis a w : C a≠A w := H.jdis a w
  let AC : Fin (((B.k i+1)+1)+(B.k j+1))→CentroidBlock m := Fin.addCases A C
  have allm w : AC w∈base := Fin.addCases (motive:=fun w=>AC w∈base)
    (fun w=>by simpa only [AC,Fin.addCases_left] using H.mem w)
    (fun w=>by simpa only [AC,Fin.addCases_right] using B.am j w) w
  have alld : Function.Injective AC := fin_join_injective_disjoint A C H.inj (B.ai j)
    (fun a b=>Ne.symm (dis b a))
  have Fd k w : B.F k≠AC w := Fin.addCases (motive:=fun w=>B.F k≠AC w)
    (fun w=>by simpa only [AC,Fin.addCases_left] using H.fdis k w)
    (fun w=>by simpa only [AC,Fin.addCases_right] using B.fa k _ w) w
  have uz : RealConverges u 0 := kz ▸ Sρ _ _ rates.wl
  obtain ⟨a,xa⟩ := xnz
  have gap := vanishing_to_nonzero_scale_ratio (fun t=>G t a) g κ (x a) xa
    (fun t=>compact_weight_positive _ _) (Sσ _ _ (H.stage.small a)) (xG a)
  have rew l : x l= -(c*q l) := by have ee:=ce l;grind only
  have deficit := nested_fine_macro_deficit_limit U V Pr Vr κ u K x q
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (rates.wp _))
    wL uz xL (fun j=>Sρ _ _ (rates.ownMacroL j))
    (two_prepared_blocks_relative_score Wρ Zρ P.o good sρ (fun t=>sp (ρ t)) K P.S A C (B.am j) dis
      α β (fun t a=>le_of_lt (PC.ap t a)) PC.am D QC)
  have br := covered_raw_within_rate (fun t a=>Z t (C a)) (p j).α s (p j).major K K0
    (p j).ap (p j).major0 (p j).majorN
    (fun t u w ne=>P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (B.am j u) (B.am j w) (fun h=>ne (B.ai j h))) (p j).majorL
  have cRoom ei a : ∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (Cal t ei a/(g t*α t a))≤C := by
    obtain ⟨C,C0,N,CL⟩ := H.stage.cRoom ei a
    exact ⟨C,C0,N,fun t ht=>CL (σ t) (Nat.le_trans ht (AwgnBisection.strict_steps_ge_id σ ss t))⟩
  obtain ⟨J,θ,θp,θm,θrate,eprobe,qprobe,vprobe,wprobe,zprobe,xprobe⟩ := multistage_card_five_exact_retune_from_actual_rates
    bc c1 c2 c3 c4 rfl rfl rfl rfl Wρ E q z z' z'' z''' H.pInd QI Eq Ez Ez' Ez'' Ez''' Zρ P.o good A C allm alld
    sρ κ g u I Jj Jk Jl K P.H P.Q P.S P.G fr (fun t=>H.stage.gp (σ t))
    (fun _=>compact_weight_positive _ _) (fun _=>rates.wp _) (fun _=>compact_weight_positive _ _) (fun _=>compact_weight_positive _ _)
    (fun _=>compact_weight_positive _ _) (fun _=>compact_weight_positive _ _) gap α Cal β (fun t=>H.stage.tp (σ t)) (fun t=>H.stage.tm (σ t)) PC.ap PC.am cRoom c (-(dot x q)) cp
    (fun a b=>Sσ _ _ (H.stage.cL a b)) (fun b=>Sρ _ _ (rates.macroL b)) (fun b=>Sρ _ _ (rates.rawScaledL c1 b)) (fun b=>Sρ _ _ (rates.rawScaledL c2 b)) (fun b=>Sρ _ _ (rates.rawScaledL c3 b)) (fun b=>Sρ _ _ (rates.rawScaledL c4 b))
    (fun b=>by rw [←rew b];exact xG b) deficit
    (Sρ _ _ (rates.fine c1)) (Sρ _ _ (rates.fine c2)) (Sρ _ _ (rates.fine c3)) (Sρ _ _ (rates.fine c4)) (fun a=>Sσ _ _ (H.stage.sr a)) (fun a=>Sρ _ _ (rates.scaleRoom a))
    (fun a b=>Sσ _ _ (H.stage.rate a b)) (fun a b=>Sρ _ _ (br a b))
  let η := fun t=>t+J
  have es : StrictSteps η := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J
  let τ := fun t=>ρ (η t)
  have ts := strict_steps_compose_sequences ρ η rs es
  let Sτ := fun (U : Nat→R) (a : R) (H : RealConverges U a)=>limit_along_strict_steps U a H τ ts
  let fr' := physical_mixed_frame_along_strict_steps Z P.W P.o good s K P.H P.Q P.S P.G τ ts P.frame
  let Head := joinVectors E L3
  have HV : CoordinateIndependent Head := AwgnFieldProjection.independent_orthogonal_join _ _ H.pInd LI (fun i j=>
    Fin.cases (motive:=fun j=>dot (E i) (L3 j)=0) (Eq i) (fun a=>H.pTail i (cast a).succ) j)
  have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  have zn w a : dot (P.W0 w) (V2 a)=0 := geom.2.1 _ (B.am j (cast a).succ) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am j (cast a).succ)) w
  have Hn w l : dot (P.W0 w) (Head l)=0 := Fin.addCases (motive:=fun l=>dot (P.W0 w) (Head l)=0)
    (fun l=>by simpa only [Head,joinVectors,Fin.addCases_left] using H.pW w l)
    (fun l=>by
      simp only [Head,joinVectors,Fin.addCases_right]
      exact Fin.cases (motive:=fun l=>dot (P.W0 w) (L3 l)=0) ((p j).Wval w) (zn w) l) l
  have tailY b u : dot (V2 b) (y u)=0 := positive_dependency_polar_is_orthogonal (fun a=>v (C a)) (B.l j) (B.lp j) (B.lz j) (y u)
    (fun a=>projected_polar_from_diverging_anchor (fun t=>Z t (C a)) (fun t=>Z t (B.F u))
      (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t (C a)) 0) _ _ K
      (fun _=>le_of_lt (compact_weight_positive _ _)) (by simpa only [C,B.az] using P.iw _ (B.am j a))
      (P.iv _ (B.am j a)) (yl u)
      (fun t=>P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (B.am j a) (B.fm u) (Ne.symm (B.fa u j a)))) (cast b).succ
  have Hy l u : dot (Head l) (y u)=0 := Fin.addCases (motive:=fun l=>dot (Head l) (y u)=0)
    (fun l=>by simpa only [Head,joinVectors,Fin.addCases_left] using H.pY l u)
    (fun l=>by simp only [Head,joinVectors,Fin.addCases_right];exact
      Fin.cases (motive:=fun l=>dot (L3 l) (y u)=0) (yQ u) (fun b=>tailY b u) l) l
  let M := fun t=>orthogonalResidual (P.W (τ t)) (fr'.2.2.2.2.2.2.2.1 t)
    (coordinates (fun u=>Z (τ t) (AC u)) (θ t))
  have probes t l : dot (Head l) (M t)=0 := Fin.addCases (motive:=fun l=>dot (Head l) (M t)=0)
    (fun l=>by simpa only [Head,joinVectors,Fin.addCases_left] using eprobe t l)
    (fun l=>by
      simp only [Head,joinVectors,Fin.addCases_right]
      rw [L3E]
      rcases five_probe_index_cases l with rfl|rfl|rfl|rfl|rfl
      · exact qprobe t
      · exact vprobe t
      · exact wprobe t
      · exact zprobe t
      · exact xprobe t) l
  let k := 7-((B.k i+1)+5)
  have count := B.two_tail_count hq i j ij
  have hsize := B.height_count
  have dim : (B.k i+1)+5+k=7 := by dsimp [k];omega
  have out := prepared_single_merge_no_guards_terminalSevenResidual fr' ω v B.F y AC (by omega) allm alld B.fm Fd
    (fun i j=>Sτ _ _ (yl i j)) Head HV Hn Hy dim (fun i j=>Sτ _ _ (P.WL i j)) (fun t=>sp (τ t))
    (fun D h=>Sτ _ _ (P.iw D h)) (fun D h j=>Sτ _ _ (P.iv D h j)) θ θp θm θrate probes
  have eu : (1+f)-k=f+h-7 := by dsimp [k];omega
  rw [eu] at out
  rcases out with ⟨⟨out⟩⟩|⟨δ,ds,score⟩
  · exact Or.inl ⟨⟨fun t=>τ (out.σ t),strict_steps_compose_sequences τ out.σ ts out.ss,
      out.a,out.A,out.apos,out.ag,out.fa,out.θ,out.tp,out.tm,out.score⟩⟩
  · exact Or.inr ⟨fun t=>τ (δ t),strict_steps_compose_sequences τ δ ts ds,score⟩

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
