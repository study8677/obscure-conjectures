import AWGNFourteenthLastThreePositiveTerminalSevenResidual
import AWGNPhysicalPairedHistoryFromActualRates
import AWGNFourteenthRankThreeOpposedTwoGuardPacket
import AWGNHistoryPreparedSingleSpareTerminalSevenResidual
import AWGNNestedSharpFromActualRate

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 32000000 in
theorem RankThreeOpposedTwoGuardPacketSeven.opposed_head_and_retained_close {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j₀ : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+7)→R} {H : FourteenthOpposedInitialBlendSevenResidual B i j₀ P y} {j : Fin B.q}
    (R0 : RankThreeOpposedTwoGuardPacketSeven H (fun _=>j)) (ji : j≠i) (jj : j≠j₀)
    (rank : (B.k i+B.k j₀)+B.k j=3)
    (d : Fin B.b) (qd : dot (P.cov j₀).pk.val (v (B.D d))=0)
    (gd : dot (P.cov j).pk.val (v (B.D d))=0)
    (qy : ∀ u,dot (P.cov j).pk.val (y u)=0)
    (Ωz : R0.Ω=0) (kz : (P.cov j).pk.weight=0) (c : R) (cp : 0<c)
    (ce : ∀ a,R0.x a+c*(P.cov j).pk.val a=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ u a,RealConverges (fun t=>Z t (B.F u) a) (y u a)) :
    OneMacroTerminalSevenResidual base Z B.F f := by
  have ip := B.kpos i
  have jp := B.kpos j₀
  have kp := B.kpos j
  have pair : B.k j=1 := by omega
  have dim : (((B.k i+B.k j₀)+1)+2)+1+1=7 := by omega
  classical
  let σ := R0.σ
  have ss := R0.ss
  let x := R0.x
  let D := R0.head
  have wL := Ωz ▸ R0.wL
  have xL := R0.xL
  have xG := R0.xG
  let A := B.opposedSites i j₀
  let C := B.A j
  let good := fun D=>D∈base
  let p := fun u=>(P.cov u).pk
  let q := (p j).val
  let E := B.opposedProbes i j₀ (P.cov j₀).pk.val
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
  let PC := (p j).rebase ρ rs
  let QC := PC.asPrepared (fun t=>sp (ρ t))
  let β := PC.α
  let V := fun t=>coordinates (fun u=>Zρ t (C u)) (β t)
  let Vr := fun t=>orthogonalResidual (fun u=>Wρ t (QC.p u)) (QC.hp t) (V t)
  obtain ⟨rates⟩ := (P.cov j).centered P.WL P.frame (B.am j) kz (B.lp j) (B.lm j) (B.lz j) (fun l=>P.iv _ (B.am j l))
  let u := fun t=>rates.w (ρ t)
  have bc : B.k j+1=2 := by rw [pair]
  let idx : Fin (B.k j) := ⟨0,B.kpos j⟩
  let c1 := idx.succ
  let z := v (C c1)
  let I := fun t=>compactSiteWeight (fun _ : Fin 1=>Zρ t (C c1)) 0
  have vz_nz : ∃ j,z j≠0 := by
    apply Classical.byContradiction
    intro none
    let c : Fin (B.k j)→R := fun u=>if u=idx then 1 else 0
    have C0 l : finSum (fun u=>c u*v (C u.succ) l)=0 := by
      have zz : z l=0 := Classical.byContradiction (fun he=>none ⟨l,he⟩)
      have E : (fun u=>c u*v (C u.succ) l)=(fun _=>0) := by
        funext u
        by_cases he : u=idx
        · subst u;change c idx*z l=0;rw [zz,AwgnFieldToolkit.mul_zero]
        · simp only [c,he,ite_false,AwgnFieldToolkit.zero_mul]
      rw [E,AwgnFieldProjection.finSum_zero]
    have impossible := B.tail_independent j c C0 idx
    simp only [c,ite_true] at impossible
    grind only
  have xnz : ∃ l,x l≠0 := by
    obtain ⟨u,nu⟩ := physical_covering_val_nonzero_of_weight_zero (p j) kz
    refine ⟨u,?_⟩
    intro hz
    have E:=ce u
    change x u+c*q u=0 at E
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
  have zp : 0<dot z z := pos z vz_nz
  have qz : dot q z=0 := (dot_comm _ _).trans ((p j).Aval c1)
  have Eq e : dot (E e) q=0 := H.pOther e j ji jj
  have Ez e : dot (E e) z=0 := by
    refine Fin.cases (motive:=fun e=>dot (E e) z=0) ?_ ?_ e
    · have geo := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o good
        B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
        (fun _ : Fin 1=>⟨j,c1⟩) id (fun t=>Nat.lt_succ_self t) p y yl P.iw P.iv
      change dot (p j₀).val (v (B.A j c1))=0
      rw [dot_comm]
      simpa only [Fin.addCases_left] using geo.2.1 0 (Fin.castAdd f j₀)
    · intro e
      refine Fin.addCases (motive:=fun e=>dot (E e.succ) z=0) ?_ ?_ e
      · intro a
        simpa only [E,z,C,FourteenthLowFamilyLabelsSevenResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left]
          using B.ao i j (Ne.symm ji) a.succ c1
      · intro a
        simpa only [E,z,C,FourteenthLowFamilyLabelsSevenResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right]
          using B.ao j₀ j (Ne.symm jj) a.succ c1
  have dis a w : C a≠A w := Fin.addCases (motive:=fun w=>C a≠A w)
    (fun w=>by simpa only [A,C,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_left] using B.dis j i ji a w)
    (fun w=>by simpa only [A,C,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_right] using B.dis j j₀ jj a w) w
  let AC : Fin (((B.k i+1)+(B.k j₀+1))+(B.k j+1))→CentroidBlock m := Fin.addCases A C
  have allm w : AC w∈base := Fin.addCases (motive:=fun w=>AC w∈base)
    (fun w=>by simpa only [AC,Fin.addCases_left] using H.mem w)
    (fun w=>by simpa only [AC,Fin.addCases_right] using B.am j w) w
  have alld : Function.Injective AC := fin_join_injective_disjoint A C H.inj (B.ai j)
    (fun a b=>Ne.symm (dis b a))
  have uz : RealConverges u 0 := kz ▸ Sρ _ _ rates.wl
  obtain ⟨a,xa⟩ := xnz
  have gap := vanishing_to_nonzero_scale_ratio (fun t=>G t a) g κ (x a) xa
    (fun t=>compact_weight_positive _ _) (Sσ _ _ (H.van a)) (xG a)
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
    obtain ⟨C,C0,N,CL⟩ := H.cRoom ei a
    exact ⟨C,C0,N,fun t ht=>CL (σ t) (Nat.le_trans ht (AwgnBisection.strict_steps_ge_id σ ss t))⟩
  obtain ⟨J,θ,θp,θm,θrate,probes,gh,Cal',ghp,small',sr',room',CL'⟩ := multistage_card_two_history_retune_from_actual_rates
    bc c1 rfl Wρ E q z H.pInd qp zp qz Eq Ez Zρ P.o good A C allm alld
    sρ κ g u I K P.H P.Q P.S P.G fr (fun t=>sp (ρ t)) (fun t=>H.gp (σ t))
    (fun _=>compact_weight_positive _ _) (fun _=>rates.wp _) (fun _=>compact_weight_positive _ _)
    gap α Cal β (fun t=>H.pos (σ t)) (fun t=>H.mass (σ t)) PC.ap PC.am cRoom c (-(dot x q)) cp
    (fun a b=>Sσ _ _ (H.cL a b)) (fun b=>Sρ _ _ (rates.macroL b)) (fun b=>Sρ _ _ (rates.rawScaledL c1 b))
    (fun b=>by rw [←rew b];exact xG b) deficit
    (Sρ _ _ (rates.fine c1)) (fun a=>Sσ _ _ (H.room a)) (fun a=>Sρ _ _ (rates.scaleRoom a))
    (fun a b=>Sσ _ _ (H.rate a b)) (fun a b=>Sρ _ _ (br a b))

  let η := fun t=>ρ (t+J)
  have ηs := strict_steps_compose_sequences ρ (fun t=>t+J) rs (fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J)
  let QV : Fin 2→Fin (n+7)→R := Fin.cases q (fun _=>z)
  let Head := joinVectors E QV
  have HV : CoordinateIndependent Head := AwgnFieldProjection.independent_orthogonal_join _ _ H.pInd
    (independent_orthogonal_cons q (fun _ : Fin 1=>z) qp (one_row_independent_of_positive z zp) (fun _=>qz))
    (fun i j=>Fin.cases (motive:=fun j=>dot (E i) (QV j)=0) (Eq i) (fun _=>Ez i) j)
  have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  have zn w : dot (P.W0 w) z=0 := geom.2.1 _ (B.am j c1) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am j c1)) w
  have Hn w l : dot (P.W0 w) (Head l)=0 := Fin.addCases (motive:=fun l=>dot (P.W0 w) (Head l)=0)
    (fun l=>by simpa only [Head,joinVectors,Fin.addCases_left] using H.pW w l)
    (fun l=>by
      simp only [Head,joinVectors,Fin.addCases_right]
      exact Fin.cases (motive:=fun l=>dot (P.W0 w) (QV l)=0) ((p j).Wval w) (fun _=>zn w) l) l
  have Fd u a : B.F u≠AC a := Fin.addCases (motive:=fun a=>B.F u≠AC a)
    (fun a=>by simpa only [AC,Fin.addCases_left] using H.fdis u a)
    (fun a=>by simpa only [AC,Fin.addCases_right] using B.fa u j a) a
  have Dsep a : B.D d≠A a := Fin.addCases (motive:=fun a=>B.D d≠A a)
    (fun a=>by simpa only [A,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_left] using B.da d i a)
    (fun a=>by simpa only [A,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_right] using B.da d j₀ a) a
  have Dm a : B.D d≠AC a := Fin.addCases (motive:=fun a=>B.D d≠AC a)
    (fun a=>by simpa only [AC,Fin.addCases_left] using Dsep a)
    (fun a=>by simpa only [AC,Fin.addCases_right] using B.da d j a) a
  have Ed a : dot (E a) (v (B.D d))=0 := Fin.cases (motive:=fun a=>dot (E a) (v (B.D d))=0) qd
    (fun u=>Fin.addCases (motive:=fun u=>dot (E u.succ) (v (B.D d))=0)
      (fun u=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ed i u.succ d)
      (fun u=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ed j₀ u.succ d) u) a
  have Hd a : dot (Head a) (v (B.D d))=0 := Fin.addCases (motive:=fun a=>dot (Head a) (v (B.D d))=0)
    (fun a=>by simpa only [Head,joinVectors,Fin.addCases_left] using Ed a)
    (fun a=>by
      simp only [Head,joinVectors,Fin.addCases_right]
      exact Fin.cases (motive:=fun a=>dot (QV a) (v (B.D d))=0) gd (fun _=>B.ed j c1 d) a) a
  have zy u : dot z (y u)=0 := by
    have geo := simplex_family_compact_pair_geometry (fun i=>B.k i+1) P.W P.W0 P.WL Z P.o good
      B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
      (fun _ : Fin 1=>⟨j,c1⟩) id (fun t=>Nat.lt_succ_self t) p y yl P.iw P.iv
    simpa only [z,C,Fin.addCases_right] using geo.2.1 0 (Fin.natAdd B.q u)
  have Hy l u : dot (Head l) (y u)=0 := Fin.addCases (motive:=fun l=>dot (Head l) (y u)=0)
    (fun l=>by simpa only [Head,joinVectors,Fin.addCases_left] using H.pY l u)
    (fun l=>by
      simp only [Head,joinVectors,Fin.addCases_right]
      exact Fin.cases (motive:=fun l=>dot (QV l) (y u)=0) (qy u) (fun _=>zy u) l) l
  have VI : CoordinateIndependent (fun _ : Fin 1=>v (B.D d)) :=
    independent_injective_owner_subframe (fun d=>v (B.D d)) B.dd
      (fun _ : Fin 1=>d) (fun u w _=>Subsingleton.elim u w)
  have result := history_prepared_single_spare_terminalSevenResidual (budget:=1) P.W P.W0 P.WL Z P.o s K P.H P.Q P.S P.G P.frame
    P.iw P.iv AC (by omega) allm alld (B.D d) (B.dm d) Dm (B.dz d) B.F B.fm Fd (B.df d)
    Head HV Hn Hd VI y yl Hy sp dim η ηs θ θp θm θrate probes gh Cal' ghp small' sr' room' CL'
  simpa only [show (1+f)-1=f by omega] using result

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
