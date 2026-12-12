import AWGNPreparedSingleMergeNoGuardsSevenResidual
import AWGNFourteenthThreeLowOpposedFirstCompactSevenResidual
import AWGNPhysicalTriangleRetuneFromActualRates
import AWGNThreeSimplexRankOneDoubleClosedFive

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 32000000 in
theorem FourteenthOpposedInitialBlendSevenResidual.rank_five_remaining_triangle_terminal {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h}
    {i j : Fin B.q} (rank : B.k i+B.k j=3)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+7)→R}
    (H : FourteenthOpposedInitialBlendSevenResidual B i j P y)
    (k : Fin B.q) (ki : k≠i) (kj : k≠j) (tri : B.k k=2)
    (dep : H.secondDivergent k) (K0 : 0≤K) (sp : ∀ t,0<s t)
    (yl : ∀ u l,RealConverges (fun t=>Z t (B.F u) l) (y u l)) :
    OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  classical
  obtain ⟨σ,ss,x,D,kz,wL,xL,xG,_xM,⟨c,cp,ce⟩,yQ⟩ := dep
  let A := B.opposedSites i j
  let C := B.A k
  let good := fun D=>D∈base
  let p := fun u=>(P.cov u).pk
  let q := (p k).val
  let E := B.opposedProbes i j (p j).val
  let ρ := fun t=>σ t+H.J
  have rs : StrictSteps ρ := fun t=>Nat.add_lt_add_right (ss t) H.J
  let Sρ := fun (U : Nat→R) (a : R) (H : RealConverges U a)=>limit_along_strict_steps U a H ρ rs
  let Sσ := fun (U : Nat→R) (a : R) (H : RealConverges U a)=>limit_along_strict_steps U a H σ ss
  let Wρ := fun t=>P.W (ρ t)
  let Zρ := fun t=>Z (ρ t)
  let sρ := fun t=>s (ρ t)
  let fr := physical_mixed_frame_along_strict_steps Z P.W P.o good s K P.H P.Q P.S P.G ρ rs P.frame
  let α := fun t=>H.α (σ t)
  let Cal := fun t=>H.Cal (σ t)
  let g := fun t=>H.g (σ t)
  let U := fun t=>coordinates (fun u=>Zρ t (A u)) (α t)
  let Pr := fun t=>orthogonalResidual (fun u=>Wρ t (D.p u)) (D.hp t) (U t)
  let G := fun t=>orthogonalResidual (Wρ t) (fr.2.2.2.2.2.2.2.1 t) (U t)
  let κ := fun t=>compactSiteWeight (fun _ : Fin 1=>Pr t) 0
  let PC := (p k).rebase ρ rs
  let QC := PC.asPrepared (fun t=>sp (ρ t))
  let β := PC.α
  let V := fun t=>coordinates (fun u=>Zρ t (C u)) (β t)
  let Vr := fun t=>orthogonalResidual (fun u=>Wρ t (QC.p u)) (QC.hp t) (V t)
  obtain ⟨rates⟩ := (P.cov k).centered P.WL P.frame (B.am k) kz (B.lp k) (B.lm k) (B.lz k) (fun l=>P.iv _ (B.am k l))
  let u := fun t=>rates.w (ρ t)
  have bc : B.k k+1=3 := by rw [tri]
  let cast := Fin.cast tri.symm
  let c1 := (cast (0:Fin 2)).succ
  let c2 := (cast (1:Fin 2)).succ
  let z := v (C c1)
  let z' := v (C c2)
  let V2 : Fin 2→Fin (n+7)→R := fun i=>v (C (cast i).succ)
  let I := fun t=>compactSiteWeight (fun _ : Fin 1=>Zρ t (C c1)) 0
  let Jj := fun t=>compactSiteWeight (fun _ : Fin 1=>Zρ t (C c2)) 0
  have xnz : ∃ l,x l≠0 := by
    obtain ⟨u,nu⟩ := physical_covering_val_nonzero_of_weight_zero (p k) kz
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
  have qp : 0<dot q q := pos q (physical_covering_val_nonzero_of_weight_zero (p k) kz)
  have V2I : CoordinateIndependent V2 := independent_rows_cast tri.symm (fun u=>v (C u.succ)) (B.tail_independent k)
  let L3 : Fin 3→Fin (n+7)→R := Fin.cases q V2
  have LI : CoordinateIndependent L3 := independent_orthogonal_cons q V2 qp V2I
    (fun u=>(dot_comm _ _).trans ((p k).Aval (cast u).succ))
  have L3E : L3=Fin.cases q (Fin.cases z (fun _ : Fin 1=>z')) := by
    funext i
    refine Fin.cases (motive:=fun i=>L3 i=Fin.cases q (Fin.cases z (fun _ : Fin 1=>z')) i) rfl ?_ i
    exact Fin.cases (motive:=fun i=>L3 i.succ=Fin.cases q (Fin.cases z (fun _ : Fin 1=>z')) i.succ)
      rfl (fun l=>by have eq:l=0:=Subsingleton.elim _ _;rw [eq];rfl)
  have QI : CoordinateIndependent (Fin.cases q (Fin.cases z (fun _ : Fin 1=>z'))) := L3E ▸ LI
  have Eq e : dot (E e) q=0 := H.pOther e k ki kj
  have ET e (u : Fin (B.k k)) : dot (E e) (v (C u.succ))=0 := by
    refine Fin.cases (motive:=fun e=>dot (E e) (v (C u.succ))=0) ?_ ?_ e
    · change dot (p j).val (v (B.A k u.succ))=0
      rw [dot_comm]
      have geo := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o good
        B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
        (fun _ : Fin 1=>⟨k,u.succ⟩) id (fun t=>Nat.lt_succ_self t) p y yl P.iw P.iv
      simpa only [Fin.addCases_left] using geo.2.1 0 (Fin.castAdd f j)
    · intro e
      refine Fin.addCases (motive:=fun e=>dot (E e.succ) (v (C u.succ))=0) ?_ ?_ e
      · intro a
        simpa only [C,E,FourteenthLowFamilyLabelsSevenResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ao i k (Ne.symm ki) a.succ u.succ
      · intro a
        simpa only [C,E,FourteenthLowFamilyLabelsSevenResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ao j k (Ne.symm kj) a.succ u.succ
  have Ez e : dot (E e) z=0 := ET e (cast 0)
  have Ez' e : dot (E e) z'=0 := ET e (cast 1)
  have dis a w : C a≠A w := by
    refine Fin.addCases (motive:=fun w=>C a≠A w) ?_ ?_ w
    · intro t;simpa only [A,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_left,C] using B.dis k i ki a t
    · intro t;simpa only [A,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_right,C] using B.dis k j kj a t
  let AC : Fin (((B.k i+1)+(B.k j+1))+(B.k k+1))→CentroidBlock m := Fin.addCases A C
  have allm w : AC w∈base := Fin.addCases (motive:=fun w=>AC w∈base)
    (fun w=>by simpa only [AC,Fin.addCases_left] using H.mem w)
    (fun w=>by simpa only [AC,Fin.addCases_right] using B.am k w) w
  have alld : Function.Injective AC := fin_join_injective_disjoint A C H.inj (B.ai k)
    (fun a b=>Ne.symm (dis b a))
  have Fd u w : B.F u≠AC w := Fin.addCases (motive:=fun w=>B.F u≠AC w)
    (fun w=>by simpa only [AC,Fin.addCases_left] using H.fdis u w)
    (fun w=>by simpa only [AC,Fin.addCases_right] using B.fa u k w) w
  have uz : RealConverges u 0 := kz ▸ Sρ _ _ rates.wl
  obtain ⟨a,xa⟩ := xnz
  have gap := vanishing_to_nonzero_scale_ratio (fun t=>G t a) g κ (x a) xa
    (fun t=>compact_weight_positive _ _) (Sσ _ _ (H.van a)) (xG a)
  have rew l : x l= -(c*q l) := by have ee:=ce l;grind only
  have deficit := nested_fine_macro_deficit_limit U V Pr Vr κ u K x q
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (rates.wp _))
    wL uz xL (fun j=>Sρ _ _ (rates.ownMacroL j))
    (two_prepared_blocks_relative_score Wρ Zρ P.o good sρ (fun t=>sp (ρ t)) K P.S A C (B.am k) dis
      α β (fun t a=>le_of_lt (PC.ap t a)) PC.am D QC)
  have br := covered_raw_within_rate (fun t a=>Z t (C a)) (p k).α s (p k).major K K0
    (p k).ap (p k).major0 (p k).majorN
    (fun t u w ne=>P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (B.am k u) (B.am k w) (fun h=>ne (B.ai k h))) (p k).majorL
  have cRoom ei a : ∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (Cal t ei a/(g t*α t a))≤C := by
    obtain ⟨C,C0,N,CL⟩ := H.cRoom ei a
    exact ⟨C,C0,N,fun t ht=>CL (σ t) (Nat.le_trans ht (AwgnBisection.strict_steps_ge_id σ ss t))⟩
  obtain ⟨J,θ,θp,θm,θrate,eprobe,qprobe,vprobe,wprobe⟩ := multistage_card_three_exact_retune_from_actual_rates
    bc c1 c2 rfl rfl Wρ E q z z' H.pInd QI Eq Ez Ez' Zρ P.o good A C allm alld
    sρ κ g u I Jj K P.H P.Q P.S P.G fr (fun t=>H.gp (σ t))
    (fun _=>compact_weight_positive _ _) (fun _=>rates.wp _) (fun _=>compact_weight_positive _ _) (fun _=>compact_weight_positive _ _)
    gap α Cal β (fun t=>H.pos (σ t)) (fun t=>H.mass (σ t)) PC.ap PC.am cRoom c (-(dot x q)) cp
    (fun a b=>Sσ _ _ (H.cL a b)) (fun b=>Sρ _ _ (rates.macroL b)) (fun b=>Sρ _ _ (rates.rawScaledL c1 b)) (fun b=>Sρ _ _ (rates.rawScaledL c2 b))
    (fun b=>by rw [←rew b];exact xG b) deficit
    (Sρ _ _ (rates.fine c1)) (Sρ _ _ (rates.fine c2)) (fun a=>Sσ _ _ (H.room a)) (fun a=>Sρ _ _ (rates.scaleRoom a))
    (fun a b=>Sσ _ _ (H.rate a b)) (fun a b=>Sρ _ _ (br a b))
  let η := fun t=>t+J
  have es : StrictSteps η := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J
  let τ := fun t=>ρ (η t)
  have ts := strict_steps_compose_sequences ρ η rs es
  let Sτ := fun (U : Nat→R) (a : R) (H : RealConverges U a)=>limit_along_strict_steps U a H τ ts
  let fr' := physical_mixed_frame_along_strict_steps Z P.W P.o good s K P.H P.Q P.S P.G τ ts P.frame
  let Head := joinVectors E L3
  have HV : CoordinateIndependent Head := AwgnFieldProjection.independent_orthogonal_join _ _ H.pInd LI (fun i j=>
    Fin.cases (motive:=fun j=>dot (E i) (L3 j)=0) (Eq i) (fun a=>ET i (cast a)) j)
  have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  have zn w a : dot (P.W0 w) (V2 a)=0 := geom.2.1 _ (B.am k (cast a).succ) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am k (cast a).succ)) w
  have Hn w l : dot (P.W0 w) (Head l)=0 := Fin.addCases (motive:=fun l=>dot (P.W0 w) (Head l)=0)
    (fun l=>by simpa only [Head,joinVectors,Fin.addCases_left] using H.pW w l)
    (fun l=>by
      simp only [Head,joinVectors,Fin.addCases_right]
      exact Fin.cases (motive:=fun l=>dot (P.W0 w) (L3 l)=0) ((p k).Wval w) (zn w) l) l
  have tailY b u : dot (V2 b) (y u)=0 := positive_dependency_polar_is_orthogonal (fun a=>v (C a)) (B.l k) (B.lp k) (B.lz k) (y u)
    (fun a=>projected_polar_from_diverging_anchor (fun t=>Z t (C a)) (fun t=>Z t (B.F u))
      (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t (C a)) 0) _ _ K
      (fun _=>le_of_lt (compact_weight_positive _ _)) (by simpa only [C,B.az] using P.iw _ (B.am k a))
      (P.iv _ (B.am k a)) (yl u)
      (fun t=>P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (B.am k a) (B.fm u) (Ne.symm (B.fa u k a)))) (cast b).succ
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
      let F3 : Fin 3→Fin (n+7)→R := Fin.cases q (Fin.cases z (fun _ : Fin 1=>z'))
      rw [show L3=F3 from L3E]
      refine Fin.cases (motive:=fun l=>dot (F3 l) (M t)=0) (qprobe t) ?_ l
      refine Fin.cases (motive:=fun a=>dot (F3 a.succ) (M t)=0) (vprobe t) ?_
      intro a
      have eq : a=0 := Subsingleton.elim _ _
      subst a
      exact wprobe t) l
  have dim : ((B.k i+B.k j)+1)+3+0=7 := by omega
  have out := prepared_single_merge_no_guards_terminalSevenResidual fr' ω v B.F y AC (by omega) allm alld B.fm Fd
    (fun i j=>Sτ _ _ (yl i j)) Head HV Hn Hy dim (fun i j=>Sτ _ _ (P.WL i j)) (fun t=>sp (τ t))
    (fun D h=>Sτ _ _ (P.iw D h)) (fun D h j=>Sτ _ _ (P.iv D h j)) θ θp θm θrate probes
  have eu : (1+f)-0=f+1 := by omega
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
