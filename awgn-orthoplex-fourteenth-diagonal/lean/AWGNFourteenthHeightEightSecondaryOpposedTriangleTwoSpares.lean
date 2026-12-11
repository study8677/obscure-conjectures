import AWGNTwoHistoryCompactAlignment
import AWGNOneMacroHistorySolveSevenResidual
import AWGNNestedSharpFromActualRate
import AWGNFourteenthLowSomeGuardsInitialActivation
import AWGNHistoryPreparedSingleSpareTerminalSevenResidual
import AWGNPhysicalTriangleHistoryFromActualRates
import AWGNThreeSimplexRankOneDoubleClosedFive

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 50000000 in
theorem LowSomeGuardsInitialActivationSevenResidual.height_eight_secondary_opposed_retained_triangle_two_spares_terminal {m n f h zc : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} 
    {i j : Fin B.q} (rank : B.k i+B.k j+zc=4) (tri : B.k j=2) {d : Fin zc→Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+7)→R}
    (H : LowSomeGuardsInitialActivationSevenResidual B i j d P y) (l : Fin 2→Fin B.b) (li : Function.Injective l)
    (dl : ∀ k u,d k≠l u) (cross : ∀ k u,dot (v (B.D (d k))) (v (B.D (l u)))=0)
    (qorth : ∀ u,dot (P.cov j).pk.val (v (B.D (l u)))=0)
    (qy : ∀ u,dot (P.cov j).pk.val (y u)=0)
    (σ : Nat→Nat) (ss : StrictSteps σ) (O : HistoricalCompactOn H.stage P.W0 ω v σ)
    (oz : O.weight=0) (kz : (P.cov j).pk.weight=0)
    (c : R) (cp : 0<c)
    (ce : ∀ u,O.val u+c*(P.cov j).pk.val u=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (yl : ∀ u l,RealConverges (fun t=>Z t (B.F u) l) (y u l)) :
    OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  classical
  let x := O.val
  let D := O.block
  have wL := oz ▸ O.limW
  have xL := O.limV
  have xG := O.global
  have pol := O.polar
  let A := B.activatesSomeSites i d
  let C := B.A j
  let good := fun D=>D∈base
  let p := fun u=>(P.cov u).pk
  let q := (p j).val
  let E := B.activatesSomeProbes i d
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
  have bc : B.k j+1=3 := by rw [tri]
  let cast := Fin.cast tri.symm
  let c1 := (cast (0:Fin 2)).succ
  let c2 := (cast (1:Fin 2)).succ
  let z := v (C c1)
  let z' := v (C c2)
  let V2 : Fin 2→Fin (n+7)→R := fun i=>v (C (cast i).succ)
  let I := fun t=>compactSiteWeight (fun _ : Fin 1=>Zρ t (C c1)) 0
  let Jj := fun t=>compactSiteWeight (fun _ : Fin 1=>Zρ t (C c2)) 0
  have xnz : ∃ l,x l≠0 := by
    obtain ⟨u,nu⟩ := physical_covering_val_nonzero_of_weight_zero (p j) kz
    refine ⟨u,?_⟩
    intro hz
    have E : x u+c*q u=0 := ce u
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
  have V2I : CoordinateIndependent V2 := independent_rows_cast tri.symm (fun u=>v (C u.succ)) (B.tail_independent j)
  let L3 : Fin 3→Fin (n+7)→R := Fin.cases q V2
  have LI : CoordinateIndependent L3 := independent_orthogonal_cons q V2 qp V2I
    (fun u=>(dot_comm _ _).trans ((p j).Aval (cast u).succ))
  have L3E : L3=Fin.cases q (Fin.cases z (fun _ : Fin 1=>z')) := by
    funext i
    refine Fin.cases (motive:=fun i=>L3 i=Fin.cases q (Fin.cases z (fun _ : Fin 1=>z')) i) rfl ?_ i
    exact Fin.cases (motive:=fun i=>L3 i.succ=Fin.cases q (Fin.cases z (fun _ : Fin 1=>z')) i.succ)
      rfl (fun l=>by have eq:l=0:=Subsingleton.elim _ _;rw [eq];rfl)
  have QI : CoordinateIndependent (Fin.cases q (Fin.cases z (fun _ : Fin 1=>z'))) := L3E ▸ LI
  have Eq e : dot (E e) q=0 := H.pJ e
  have Ez e : dot (E e) z=0 := H.pTail e c1
  have Ez' e : dot (E e) z'=0 := H.pTail e c2
  have dis a w : C a≠A w := H.jdis a w
  let AC : Fin (((B.k i+1)+zc)+(B.k j+1))→CentroidBlock m := Fin.addCases A C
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
  obtain ⟨J,θ,θp,θm,θrate,pp,gh,Cal',ghp,van,sr,cr,cl⟩ := multistage_card_three_history_retune_from_actual_rates
    bc c1 c2 rfl rfl Wρ E q z z' H.pInd QI Eq Ez Ez' Zρ P.o good A C allm alld
    sρ κ g u I Jj K P.H P.Q P.S P.G fr (fun t=>sp (ρ t)) (fun t=>H.stage.gp (σ t))
    (fun _=>compact_weight_positive _ _) (fun _=>rates.wp _) (fun _=>compact_weight_positive _ _) (fun _=>compact_weight_positive _ _)
    gap α Cal β (fun t=>H.stage.tp (σ t)) (fun t=>H.stage.tm (σ t)) PC.ap PC.am cRoom c (-(dot x q)) cp
    (fun a b=>Sσ _ _ (H.stage.cL a b)) (fun b=>Sρ _ _ (rates.macroL b)) (fun b=>Sρ _ _ (rates.rawScaledL c1 b)) (fun b=>Sρ _ _ (rates.rawScaledL c2 b))
    (fun b=>by rw [←rew b];exact xG b) deficit
    (Sρ _ _ (rates.fine c1)) (Sρ _ _ (rates.fine c2)) (fun a=>Sσ _ _ (H.stage.sr a)) (fun a=>Sρ _ _ (rates.scaleRoom a))
    (fun a b=>Sσ _ _ (H.stage.rate a b)) (fun a b=>Sρ _ _ (br a b))
  let η := fun t=>t+J
  have es : StrictSteps η := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J
  let τ := fun t=>ρ (η t)
  have ts := strict_steps_compose_sequences ρ η rs es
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
  let V := fun k=>B.D (l k)
  have VI : CoordinateIndependent (fun k=>v (V k)) :=
    independent_injective_owner_subframe _ B.dd l (fun _ _ e=>li e)
  have H_e a k : dot (Head a) (v (V k))=0 := Fin.addCases (motive:=fun a=>dot (Head a) (v (V k))=0)
    (fun a=>by simpa only [Head,joinVectors,Fin.addCases_left] using H.pD (l k) (fun u=>dl u k) a (fun u=>cross u k))
    (fun a=>by
      simp only [Head,joinVectors,Fin.addCases_right]
      exact Fin.cases (motive:=fun a=>dot (L3 a) (v (V k))=0) (qorth k) (fun a=>B.ed j (cast a).succ (l k)) a) a
  have Hy a k : dot (Head a) (y k)=0 := Fin.addCases (motive:=fun a=>dot (Head a) (y k)=0)
    (fun a=>by simpa only [Head,joinVectors,Fin.addCases_left] using H.pY a k)
    (fun a=>by
      simp only [Head,joinVectors,Fin.addCases_right]
      exact Fin.cases (motive:=fun a=>dot (L3 a) (y k)=0) (qy k) (fun a=>tailY a k) a) a
  have dm k a : V k≠AC a := Fin.addCases (motive:=fun a=>V k≠AC a)
    (fun a=>by simpa only [AC,Fin.addCases_left] using H.ddis (l k) (fun u=>dl u k) a)
    (fun a=>by simpa only [AC,Fin.addCases_right] using B.da (l k) j a) a
  have hist a b (ne : a≠b) : NestedDirectedSharpGauges (fun t=>s (τ t)) (fun t=>θ t a) (fun t=>θ t b)
      (fun t=>K-dot (Z (τ t) (AC a)) (Z (τ t) (AC b))) := by
    apply directed_sharp_gauges_of_exact_rate _ _ _ _ (fun t=>sp (τ t)) (fun t=>θp t a) (fun t=>θp t b)
    simpa only [zeroSelfDeficit,ne,ite_false,τ,ρ,η,sρ,Zρ,AC] using θrate a b
  have headEq : Head=joinVectors E (Fin.cases q (Fin.cases z (fun _ : Fin 1=>z'))) := by simp only [Head,L3E]
  have pHead t : ∀ a,dot (Head a) (orthogonalResidual (P.W (τ t)) (P.frame.2.2.2.2.2.2.2.1 (τ t))
      (coordinates (fun i=>Z (τ t) (AC i)) (θ t)))=0 := by rw [headEq];exact pp t
  have cHead a k : RealConverges (fun t=>coordinates (fun j=>orthogonalResidual (P.W (τ t))
      (P.frame.2.2.2.2.2.2.2.1 (τ t)) (Z (τ t) (AC j))) (Cal' t a) k) (Head a k) := by rw [headEq];exact cl a k
  let step : ActivatedSimplexGuards P.W Z P.o good s K P.H P.Q P.S P.G P.frame AC Head :=
    ⟨τ,ts,θ,θp,θm,θrate,pHead,gh,ghp,van,sr,(fun a b ne=>Or.inr (hist a b ne)),Cal',cHead,cr⟩
  have dim : ((B.k i+zc)+3)+0+2=7 := by omega
  let state : OneMacroHistoryStateSevenResidual base P.W P.W0 Z P.o s K P.H P.Q P.S P.G P.frame ω v B.F y 0 2 :=
    ⟨_,(B.k i+zc)+3,dim,AC,Head,V,(by omega),allm,alld,Fd,(fun k=>B.dm (l k)),
      (fun _ _ e=>li (B.di e)),dm,(fun k=>B.df (l k)),(fun k=>B.dz (l k)),HV,Hn,H_e,Hy,VI,
      (fun i j ne=>B.doff (l i) (l j) (fun h=>ne (li h))),step⟩
  simpa only [show 1+f-0=f+1 by omega] using OneMacroHistoryStateSevenResidual.solve P.WL P.iv P.iw K0 sp B.fm yl 2 state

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
